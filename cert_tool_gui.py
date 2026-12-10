#!/usr/bin/env python3
"""
cert_tool_gui.py - Water Bar certificate provisioning tool (Tkinter GUI).

Flow (per the "Certificate creation process" doc):
  CSR from bar ("generatecsr <VSN> 0")  ->  base64(PEM)  ->  POST signCSR
  ->  base64-decode response  ->  <VSN>.pem  ->  "set_crtver 0 [VSN]" + PEM to bar

Secrets are never stored in code or on disk:
  API key       - field in the window, or STRAUSS_API_TOKEN env var
  Unlock code   - field in the window, or BAR_DEBUG_UNLOCK env var

Build (folder build - Cortex XDR blocks onefile):
  python -m PyInstaller --noconfirm --clean --onedir --noconsole --name CertTool
         --hidden-import serial.tools.list_ports cert_tool_gui.py
"""

import base64
import json
import os
import queue
import re
import subprocess
import sys
import threading
import time
from datetime import datetime
from pathlib import Path
import tkinter as tk
from tkinter import ttk, messagebox, scrolledtext, filedialog

import requests
import urllib3
import serial
import serial.tools.list_ports

# Internal endpoint: self-signed / intercepted cert - verification off on purpose
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

APP_NAME = "Water Bar Cert Tool"
APP_VERSION = "1.9.0"

# ============================================================
# CONFIG
# ============================================================
ENVIRONMENTS = {
    # Confirmed in the process doc (the "costumer" spelling is real)
    "TST": {"api_base": "https://sweltstcostumerapp.strauss-water.com",
            "login_url": None, "auth": "key"},
    # Unverified: login works from the VM, signCSR returned 403 with op1 token
    "DEV": {"api_base": "https://sweldevoperatorappv3.azurewebsites.net",
            "login_url": "https://sweldevoperatorappv3.azurewebsites.net/public/internal/login",
            "auth": "login"},
}
SIGN_PATH = "/techapp/api/v1/device/{vsn}/signCSR"

BAUD = 115200
EOL = b"\r"              # single commands: CR works on both HMI and HC

# Line endings for the multi-line set_crtver block: (between lines, after last line).
# HMI console expects CRLF (WB Device Terminal uses "\r\n" for HMI, "\r" for HC).
EOL_MODES = {
    # Exact copy of a known-good file sent with Br@y "Send File" (raw bytes):
    # CRLF between lines, NOTHING after "-----END CERTIFICATE-----"
    "CRLF-noend": ("\r\n", ""),
    "CRLF": ("\r\n", "\r\n"),
    "LF+CR": ("\n", "\r"),
    "CR": ("\r", "\r"),
}
EOL_ORDER = ["CRLF-noend", "CRLF", "LF+CR", "CR"]
ERR_MARKER = "CMD EXECUTE ERROR"
SETTINGS_FILE = "settings.json"
CMD_TIMEOUT = 10.0
QUIET_GAP = 0.8
LINE_DELAY = 0.05
HTTP_TIMEOUT = 30
OUT_DIR = Path.home() / "Documents" / "CertTool"
OK_MARKER = "CMD EXECUTE OK"
KEY_WARNING = ("generatecsr creates a NEW private key on the bar.\n"
               "Any certificate signed before this becomes INVALID for this bar.\n\n"
               "Continue?")

CSR_RE = re.compile(r"-----BEGIN [A-Z ]*CERTIFICATE REQUEST-----.*?"
                    r"-----END [A-Z ]*CERTIFICATE REQUEST-----", re.DOTALL)
VSN_RE = re.compile(r"VSN\s*:\s*([A-Z0-9]{6,12})")
# Bar terminal sends ANSI color codes (e.g. ESC[97m) - must not leak into CSR
ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")

GREEN, BLUE, RED = "#2e7d32", "#1565c0", "#c62828"

# Dark theme palette
BG = "#1e1e1e"        # window background
PANEL = "#252526"     # frames
FIELD = "#2d2d30"     # entries / text areas
FG = "#d4d4d4"        # text
FG_DIM = "#8a8a8a"    # disabled text
BORDER = "#3c3c3c"
SELECT = "#264f78"


# ============================================================
# CORE (no GUI code here)
# ============================================================
def normalize_pem(text: str) -> str:
    """Keep only non-empty stripped lines, LF endings."""
    lines = [ln.strip() for ln in text.replace("\r", "\n").split("\n")]
    return "\n".join(ln for ln in lines if ln) + "\n"


def b64_encode_text(text: str) -> str:
    return base64.b64encode(text.encode("ascii")).decode("ascii")


def b64_decode_text(b64: str) -> str:
    b64 = "".join(b64.split())
    b64 += "=" * (-len(b64) % 4)
    return base64.b64decode(b64).decode("ascii", errors="replace")


def redact(s: str) -> str:
    return s[:4] + "..." + s[-4:] if len(s) > 12 else "***"


def extract_cert_from_response(body: str) -> str:
    """Response = base64 of signed cert: raw text, JSON string or JSON object."""
    value = body.strip()
    try:
        data = json.loads(value)
        if isinstance(data, str):
            value = data
        elif isinstance(data, dict):
            for k in ("certificate", "cert", "signedCertificate", "signed_cert", "pem", "data"):
                if data.get(k):
                    value = data[k]
                    break
            else:
                raise RuntimeError(f"Unknown response JSON keys: {list(data)}")
    except json.JSONDecodeError:
        pass
    value = value.strip().strip('"')
    pem = value if value.startswith("-----BEGIN") else b64_decode_text(value)
    if "-----BEGIN CERTIFICATE-----" not in pem:
        raise RuntimeError(f"Decoded response is not a certificate:\n{pem[:200]}")
    return normalize_pem(pem)


def public_key_id(pem: str) -> str:
    """SHA-256 of the DER public key of a certificate or CSR ('' if cannot parse)."""
    try:
        import hashlib
        from cryptography import x509
        from cryptography.hazmat.primitives import serialization
    except ImportError:
        return ""
    data = pem.replace("NEW CERTIFICATE REQUEST", "CERTIFICATE REQUEST").encode("ascii")
    try:
        obj = (x509.load_pem_x509_csr(data) if b"REQUEST" in data
               else x509.load_pem_x509_certificate(data))
        der = obj.public_key().public_bytes(serialization.Encoding.DER,
                                            serialization.PublicFormat.SubjectPublicKeyInfo)
        return hashlib.sha256(der).hexdigest()
    except Exception:
        return ""


def check_cert_matches_csr(cert_pem: str, csr_pem: str) -> bool:
    """True if the certificate was issued for this CSR's key. Raises if they differ."""
    a, b = public_key_id(cert_pem), public_key_id(csr_pem)
    if not a or not b:
        return False  # cannot check (library missing / parse error)
    if a != b:
        raise RuntimeError("Certificate does NOT match the bar's current key "
                           "(the bar generated a new key after this certificate was signed). "
                           "Run START again - it makes a fresh CSR, signs and loads it.")
    return True


def load_settings() -> dict:
    try:
        return json.loads((OUT_DIR / SETTINGS_FILE).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def save_settings(data: dict) -> None:
    try:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        cur = load_settings()
        cur.update(data)
        (OUT_DIR / SETTINGS_FILE).write_text(json.dumps(cur, indent=2), encoding="utf-8")
    except OSError:
        pass


def _dpapi(data: bytes, protect: bool) -> bytes:
    """Windows DPAPI: encrypt/decrypt for the current Windows user only."""
    import ctypes
    from ctypes import wintypes as W

    class BLOB(ctypes.Structure):
        _fields_ = [("cbData", W.DWORD), ("pbData", ctypes.POINTER(ctypes.c_char))]

    crypt32, kernel32 = ctypes.windll.crypt32, ctypes.windll.kernel32
    buf = ctypes.create_string_buffer(data, len(data))
    src, dst = BLOB(len(data), buf), BLOB()
    fn = crypt32.CryptProtectData if protect else crypt32.CryptUnprotectData
    # (pDataIn, description, entropy, reserved, prompt, flags, pDataOut) - same for both
    if not fn(ctypes.byref(src), None, None, None, None, 0, ctypes.byref(dst)):
        raise OSError("DPAPI call failed")
    try:
        return ctypes.string_at(dst.pbData, dst.cbData)
    finally:
        kernel32.LocalFree(dst.pbData)


def store_api_key(key: str) -> bool:
    """Save the API key encrypted with DPAPI. Windows only - never stored in plain text."""
    if sys.platform != "win32" or not key:
        return False
    blob = _dpapi(key.encode("utf-8"), protect=True)
    save_settings({"api_key_dpapi": base64.b64encode(blob).decode("ascii")})
    return True


def load_api_key() -> str:
    b64 = load_settings().get("api_key_dpapi", "")
    if not b64 or sys.platform != "win32":
        return ""
    try:
        return _dpapi(base64.b64decode(b64), protect=False).decode("utf-8")
    except Exception:
        return ""  # other Windows user / other PC - cannot decrypt


def forget_api_key() -> None:
    st = load_settings()
    if "api_key_dpapi" in st:
        st.pop("api_key_dpapi")
        try:
            (OUT_DIR / SETTINGS_FILE).write_text(json.dumps(st, indent=2), encoding="utf-8")
        except OSError:
            pass


def build_bar_lines(vsn: str, cert_pem: str, legacy: bool) -> list:
    head = f"set_crtver 0 {vsn}" if legacy else "set_crtver 0"
    return [head] + [ln for ln in cert_pem.splitlines() if ln.strip()]


class Api:
    def __init__(self, env_name: str, log):
        self.env = ENVIRONMENTS[env_name]
        self.log = log
        self.auth_header = ""
        self.session = requests.Session()
        self.session.verify = False

    def set_key(self, key: str) -> None:
        # Doc: header "Authorization: <key>" - raw key, no "Bearer"
        self.auth_header = key.strip()

    def login(self, user: str, pwd: str) -> None:
        url = self.env["login_url"]
        self.log(f"POST {url}")
        r = self.session.post(url, json={"username": user, "password": pwd}, timeout=HTTP_TIMEOUT)
        if r.status_code != 200:
            raise RuntimeError(f"Login failed: HTTP {r.status_code} {r.text[:200]}")
        token = r.json().get("access_token")
        if not token:
            raise RuntimeError("No access_token in login response")
        self.auth_header = f"Bearer {token}"
        self.log(f"Login OK, token {redact(token)}")

    def test(self) -> bool:
        # Probe the API path, not "/": Cloudflare WAF blocks the site root for
        # non-browser clients but lets /techapp/api through
        url = self.env["api_base"] + "/techapp/api/v1/"
        try:
            r = self.session.get(url, timeout=HTTP_TIMEOUT)
        except requests.RequestException as e:
            self.log(f"Host NOT reachable: {e.__class__.__name__}: {str(e)[:200]}")
            if "NameResolution" in str(e) or "getaddrinfo" in str(e):
                self.log("Hint: name not in this PC's DNS (split DNS) - try from another PC")
            elif self.env["auth"] == "login":
                self.log("Hint: DEV is a private endpoint - run from VM / VPN")
            return False
        self.log(f"GET {url} -> HTTP {r.status_code}, Server: {r.headers.get('Server', '?')}")
        body = r.text.lower()
        if "azure ai search" in body or "search service" in body:
            self.log("WARNING: answer looks like Azure AI Search - wrong host/routing")
            return False
        if "cloudflare" in body and r.status_code == 403:
            self.log("Host reachable (Cloudflare answers). GET probe is blocked by WAF - "
                     "this is normal, POST signCSR still goes through")
            return True
        self.log("Host reachable")
        return True

    def sign_csr(self, vsn: str, csr_pem: str) -> str:
        if not self.auth_header:
            raise RuntimeError("No API key / not logged in")
        url = self.env["api_base"] + SIGN_PATH.format(vsn=vsn)
        # Doc: base64 of the WHOLE PEM including BEGIN/END lines
        payload = {"csr": b64_encode_text(csr_pem)}
        headers = {"Authorization": self.auth_header, "Content-Type": "application/json"}
        self.log(f"POST {url}")
        r = self.session.post(url, json=payload, headers=headers, timeout=HTTP_TIMEOUT)
        self.log(f"HTTP {r.status_code}, {len(r.content)} bytes, "
                 f"Request-Id: {r.headers.get('Request-Id', '-')}")
        if r.status_code != 200:
            raise RuntimeError(f"signCSR failed: HTTP {r.status_code} {r.text[:300]}")
        return extract_cert_from_response(r.text)


# ============================================================
# Win32 non-overlapped serial (for RDP-redirected COM ports)
# pyserial always uses overlapped I/O; the RDP port redirector does not
# support it -> "GetOverlappedResult failed". Plain blocking I/O works,
# same as classic terminal programs.
# ============================================================
class Win32Serial:
    def __init__(self, port: str, baud: int):
        import ctypes
        from ctypes import wintypes as W
        self.ct = ctypes
        k = ctypes.WinDLL("kernel32", use_last_error=True)
        self.k = k
        k.CreateFileW.restype = W.HANDLE
        k.CreateFileW.argtypes = [W.LPCWSTR, W.DWORD, W.DWORD, ctypes.c_void_p,
                                  W.DWORD, W.DWORD, W.HANDLE]
        for fn in ("ReadFile", "WriteFile"):
            getattr(k, fn).argtypes = [W.HANDLE, ctypes.c_void_p, W.DWORD,
                                       ctypes.POINTER(W.DWORD), ctypes.c_void_p]
            getattr(k, fn).restype = W.BOOL
        k.CloseHandle.argtypes = [W.HANDLE]
        k.PurgeComm.argtypes = [W.HANDLE, W.DWORD]
        k.GetCommState.argtypes = k.SetCommState.argtypes = [W.HANDLE, ctypes.c_void_p]
        k.SetCommTimeouts.argtypes = [W.HANDLE, ctypes.c_void_p]

        class DCB(ctypes.Structure):
            _fields_ = [("DCBlength", W.DWORD), ("BaudRate", W.DWORD), ("fBits", W.DWORD),
                        ("wReserved", W.WORD), ("XonLim", W.WORD), ("XoffLim", W.WORD),
                        ("ByteSize", W.BYTE), ("Parity", W.BYTE), ("StopBits", W.BYTE),
                        ("XonChar", ctypes.c_char), ("XoffChar", ctypes.c_char),
                        ("ErrorChar", ctypes.c_char), ("EofChar", ctypes.c_char),
                        ("EvtChar", ctypes.c_char), ("wReserved1", W.WORD)]

        class TIMEOUTS(ctypes.Structure):
            _fields_ = [("ReadIntervalTimeout", W.DWORD),
                        ("ReadTotalTimeoutMultiplier", W.DWORD),
                        ("ReadTotalTimeoutConstant", W.DWORD),
                        ("WriteTotalTimeoutMultiplier", W.DWORD),
                        ("WriteTotalTimeoutConstant", W.DWORD)]

        GENERIC_RW, OPEN_EXISTING = 0xC0000000, 3
        h = k.CreateFileW("\\\\.\\" + port, GENERIC_RW, 0, None, OPEN_EXISTING, 0, None)
        if h is None or h == W.HANDLE(-1).value:
            raise OSError(f"could not open {port} (simple I/O): WinError {ctypes.get_last_error()}")
        self.h = h

        dcb = DCB()
        dcb.DCBlength = ctypes.sizeof(DCB)
        if not k.GetCommState(h, ctypes.byref(dcb)):
            self.close()
            raise OSError(f"GetCommState failed: WinError {ctypes.get_last_error()}")
        dcb.BaudRate, dcb.ByteSize, dcb.Parity, dcb.StopBits = baud, 8, 0, 0  # 8N1
        # fBinary=1, no CTS/DSR flow, DTR enable (bits 4-5 = 1), no XON/XOFF,
        # RTS enable (bits 12-13 = 1) - same line states pyserial sets
        dcb.fBits = 0x0001 | (1 << 4) | (1 << 12)
        if not k.SetCommState(h, ctypes.byref(dcb)):
            self.close()
            raise OSError(f"SetCommState failed: WinError {ctypes.get_last_error()}")

        # Plain timeouts (the MAXDWORD/MAXDWORD "return immediately" combo is not
        # supported by every driver, e.g. the RDP port redirector):
        # interval 50 ms between bytes, max 200 ms per read call
        to = TIMEOUTS(50, 0, 200, 0, 2000)
        if not k.SetCommTimeouts(h, ctypes.byref(to)):
            self.close()
            raise OSError(f"SetCommTimeouts failed: WinError {ctypes.get_last_error()}")
        self.reset_input_buffer()

    def write(self, data: bytes) -> int:
        n = self.ct.c_ulong(0)
        if not self.k.WriteFile(self.h, data, len(data), self.ct.byref(n), None):
            raise OSError(f"WriteFile failed: WinError {self.ct.get_last_error()}")
        return n.value

    def read(self, size: int) -> bytes:
        buf = self.ct.create_string_buffer(size)
        n = self.ct.c_ulong(0)
        if not self.k.ReadFile(self.h, buf, size, self.ct.byref(n), None):
            raise OSError(f"ReadFile failed: WinError {self.ct.get_last_error()}")
        return buf.raw[:n.value]

    def reset_input_buffer(self) -> None:
        self.k.PurgeComm(self.h, 0x0002 | 0x0008)  # RXABORT | RXCLEAR

    def close(self) -> None:
        if getattr(self, "h", None):
            self.k.CloseHandle(self.h)
            self.h = None


def open_serial(port: str, simple_io: bool):
    if simple_io and sys.platform == "win32":
        return Win32Serial(port, BAUD)
    return serial.Serial(port, BAUD, timeout=0.1)


class Bar:
    def __init__(self, port: str, log, simple_io: bool = False):
        self.log = log
        self.port = port
        self.simple_io = simple_io
        self.unlocked = False
        self.ser = open_serial(port, simple_io)
        # RDP delivers data in delayed bursts - need a longer silence to call it "done"
        self.quiet_gap = 2.5 if simple_io else QUIET_GAP
        log(f"Opened {port} @ {BAUD}" + (" (RDP simple I/O)" if simple_io else ""))

    def settle(self, first_wait: float, quiet: float, max_wait: float = 40.0) -> bool:
        """Wait for the bar to go quiet after port open.
        ESP32 auto-reset (DTR/RTS) may reboot it; over RDP the boot log arrives
        several seconds late. Returns True if a reboot was detected."""
        t0 = last = time.monotonic()
        got_any, rebooted = False, False
        while time.monotonic() - t0 < max_wait:
            chunk = self.ser.read(1024)
            now = time.monotonic()
            if chunk:
                got_any, last = True, now
                t = chunk.decode("ascii", errors="replace")
                if not rebooted and any(m in t for m in ("rst:", "ets ", "cpu_start", "app_main")):
                    rebooted = True
                    self.log("Bar is rebooting (port open toggles DTR/RTS) - waiting...")
            elif not got_any and now - t0 > first_wait:
                break                     # nothing at all - bar is idle
            elif got_any and now - last > quiet:
                break                     # output stopped
        self.log(f"Bar settled after {time.monotonic() - t0:.1f} s"
                 + (" (rebooted)" if rebooted else ""))
        self.ser.reset_input_buffer()
        return rebooted

    def close(self) -> None:
        try:
            self.ser.close()
        except Exception:
            pass

    def cmd(self, command: str, until: str = None, timeout: float = CMD_TIMEOUT,
            show: str = None) -> str:
        self.ser.reset_input_buffer()
        n = self.ser.write(command.encode("ascii") + EOL)
        self.log(f">>> {show or command}   ({n} bytes written)")
        return self._read(until, timeout)

    def send_block(self, lines: list, eol_mode: str, until, timeout: float = 15.0) -> str:
        """Send command + PEM lines in one write (like a terminal "send file")
        with the given line-ending mode from EOL_MODES."""
        sep, end = EOL_MODES[eol_mode]
        data = sep.join(lines).encode("ascii") + end.encode("ascii")
        self.ser.reset_input_buffer()
        self.ser.write(data)
        self.log(f">>> {lines[0]} + {len(lines) - 1} PEM lines "
                 f"({len(data)} bytes, line endings: {eol_mode})")
        return self._read(until, timeout)

    def _read(self, until, timeout) -> str:
        buf = b""
        start = last = time.monotonic()
        while time.monotonic() - start < timeout:
            chunk = self.ser.read(1024)
            if chunk:
                buf += chunk
                last = time.monotonic()
                if until and any(u in buf.decode("ascii", errors="replace")
                                 for u in ((until,) if isinstance(until, str) else until)):
                    time.sleep(0.2)
                    buf += self.ser.read(4096)
                    break
            elif buf and not until and time.monotonic() - last > self.quiet_gap:
                break
        if not buf:
            self.log("<<< (no bytes received - check port number, baud, cable)")
        text = ANSI_RE.sub("", buf.decode("ascii", errors="replace"))
        for ln in text.splitlines():
            if ln.strip():
                self.log(f"<<< {ln}")
        return text


def registry_com_ports() -> list:
    """COM names from HKLM\\HARDWARE\\DEVICEMAP\\SERIALCOMM (Windows only)."""
    if sys.platform != "win32":
        return []
    import winreg
    names = []
    try:
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DEVICEMAP\SERIALCOMM") as k:
            i = 0
            while True:
                try:
                    names.append(str(winreg.EnumValue(k, i)[1]))
                    i += 1
                except OSError:
                    break
    except OSError:
        pass
    return names


def resource_path(name: str) -> Path:
    """File bundled next to the script, or inside the PyInstaller bundle."""
    base = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))
    return base / name


def set_app_id() -> None:
    """Own taskbar identity on Windows, so the taskbar shows our icon, not python.exe's."""
    if sys.platform == "win32":
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("StraussWater.CertTool")
        except Exception:
            pass


def save(path: Path, text: str, log) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="ascii", newline="\n")
    log(f"Saved {path}")


# ============================================================
# GUI
# ============================================================
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title(f"{APP_NAME} v{APP_VERSION}")
        self._set_icon()
        self.minsize(960, 600)
        self.geometry("1040x660")
        self.q = queue.Queue()
        self.busy = False
        self.cert_pem = ""
        self.pending = None       # (vsn, cert_pem, legacy) signed but maybe not loaded yet
        self.conn = None          # persistent bar connection (port stays open)
        self._apply_dark_theme()
        self._build()
        self.refresh_ports()
        self.on_env_change()
        self.after(100, self._drain_queue)
        self.protocol("WM_DELETE_WINDOW", self.on_close)

    def _set_icon(self):
        """Window + taskbar icon; 'default' makes every dialog/Toplevel inherit it."""
        try:
            ico = resource_path("cert_tool.ico")
            if sys.platform == "win32" and ico.exists():
                self.iconbitmap(default=str(ico))
            else:
                png = resource_path("cert_tool.png")
                if png.exists():
                    self._icon_img = tk.PhotoImage(file=str(png)).subsample(8, 8)
                    self.iconphoto(True, self._icon_img)
        except Exception:
            pass  # icon is cosmetic - never block the app

    # ---------- theme ----------
    def _apply_dark_theme(self):
        self.configure(bg=BG)
        st = ttk.Style(self)
        st.theme_use("clam")  # native Windows theme ignores custom colors
        st.configure(".", background=BG, foreground=FG, fieldbackground=FIELD,
                     bordercolor=BORDER, lightcolor=BORDER, darkcolor=BORDER,
                     troughcolor=PANEL, selectbackground=SELECT, selectforeground=FG)
        st.configure("TFrame", background=BG)
        st.configure("TLabelframe", background=BG, bordercolor=BORDER)
        st.configure("TLabelframe.Label", background=BG, foreground=FG)
        st.configure("TLabel", background=BG, foreground=FG)
        st.configure("TEntry", fieldbackground=FIELD, foreground=FG, insertcolor=FG)
        st.configure("TCombobox", fieldbackground=FIELD, background=PANEL,
                     foreground=FG, arrowcolor=FG)
        st.map("TCombobox", fieldbackground=[("readonly", FIELD)],
               foreground=[("readonly", FG)], selectbackground=[("readonly", FIELD)],
               selectforeground=[("readonly", FG)])
        for w in ("TCheckbutton", "TRadiobutton"):
            st.configure(w, background=BG, foreground=FG, indicatorbackground=FIELD,
                         indicatorforeground=FG)
            st.map(w, background=[("active", BG)],
                   indicatorbackground=[("selected", BLUE), ("active", FIELD)])
        st.configure("TPanedwindow", background=BG)
        st.configure("Vertical.TScrollbar", background=PANEL, arrowcolor=FG)
        # Combobox drop-down list is a plain Tk listbox
        self.option_add("*TCombobox*Listbox.background", FIELD)
        self.option_add("*TCombobox*Listbox.foreground", FG)
        self.option_add("*TCombobox*Listbox.selectBackground", SELECT)
        self.option_add("*TCombobox*Listbox.selectForeground", FG)

    def _text(self, parent, **kw) -> scrolledtext.ScrolledText:
        """Dark ScrolledText for log / PEM / tool windows."""
        t = scrolledtext.ScrolledText(parent, font=("Consolas", 9), bg=FIELD, fg=FG,
                                      insertbackground=FG, selectbackground=SELECT,
                                      relief="flat", borderwidth=0, **kw)
        return t

    def _toplevel(self, title) -> tk.Toplevel:
        win = tk.Toplevel(self)
        win.title(title)
        win.configure(bg=BG)
        return win

    # ---------- layout ----------
    def _build(self):
        pad = {"padx": 6, "pady": 3}
        top = ttk.Frame(self)
        top.pack(fill="x", padx=8, pady=6)
        top.columnconfigure(1, weight=1)

        # Connection / auth
        c = ttk.LabelFrame(top, text="1. Server")
        c.grid(row=0, column=0, sticky="nsew", **pad)
        ttk.Label(c, text="Environment").grid(row=0, column=0, sticky="w", **pad)
        self.env_var = tk.StringVar(value="TST")
        env_cb = ttk.Combobox(c, textvariable=self.env_var, values=list(ENVIRONMENTS),
                              state="readonly", width=8)
        env_cb.grid(row=0, column=1, sticky="w", **pad)
        env_cb.bind("<<ComboboxSelected>>", lambda e: self.on_env_change())

        self.key_lbl = ttk.Label(c, text="API key")
        saved_key = load_api_key()
        self.key_var = tk.StringVar(value=saved_key or os.environ.get("STRAUSS_API_TOKEN", ""))
        self.remember_var = tk.BooleanVar(value=bool(saved_key))
        self.key_ent = ttk.Entry(c, textvariable=self.key_var, show="*", width=22)
        self.user_lbl = ttk.Label(c, text="User")
        self.user_var = tk.StringVar(value="op1")
        self.user_ent = ttk.Entry(c, textvariable=self.user_var, width=22)
        self.pwd_lbl = ttk.Label(c, text="Password")
        self.pwd_var = tk.StringVar()
        self.pwd_ent = ttk.Entry(c, textvariable=self.pwd_var, show="*", width=22)
        self.show_var = tk.BooleanVar()
        ttk.Checkbutton(c, text="show", variable=self.show_var,
                        command=self.toggle_show).grid(row=1, column=2, **pad)
        # Remember API key on this PC (DPAPI-encrypted, current Windows user only)
        self.remember_cb = ttk.Checkbutton(c, text="remember", variable=self.remember_var,
                                           command=self.on_remember_toggle)
        self.remember_cb.grid(row=2, column=2, sticky="w", **pad)
        if sys.platform != "win32":
            self.remember_cb.state(["disabled"])
        self._btn(c, "Test sign-in", BLUE, self.do_test).grid(row=3, column=0, columnspan=3,
                                                               sticky="ew", **pad)

        # Device
        d = ttk.LabelFrame(top, text="2. Bar")
        d.grid(row=0, column=1, sticky="nsew", **pad)
        ttk.Label(d, text="COM port").grid(row=0, column=0, sticky="w", **pad)
        self.port_var = tk.StringVar()
        # Editable: RDP-redirected ports may be missing from the scan - type e.g. COM41
        self.port_cb = ttk.Combobox(d, textvariable=self.port_var, width=22)
        self.port_cb.grid(row=0, column=1, sticky="w", **pad)
        self._btn(d, "Refresh", BLUE, self.refresh_ports).grid(row=0, column=2, **pad)

        ttk.Label(d, text="VSN").grid(row=1, column=0, sticky="w", **pad)
        self.vsn_var = tk.StringVar()
        ttk.Entry(d, textvariable=self.vsn_var, width=16).grid(row=1, column=1, sticky="w", **pad)
        self._btn(d, "Read VSN", BLUE, self.do_read_vsn).grid(row=1, column=2, **pad)

        ttk.Label(d, text="Bar family").grid(row=2, column=0, sticky="w", **pad)
        self.family_var = tk.StringVar(value="new")
        fam = ttk.Frame(d)
        fam.grid(row=2, column=1, columnspan=2, sticky="w")
        ttk.Radiobutton(fam, text="HMI2 / HMI3 / Shabbat", value="new",
                        variable=self.family_var).pack(anchor="w", padx=4)
        ttk.Radiobutton(fam, text="Legacy Premium 1 / Entry", value="legacy",
                        variable=self.family_var).pack(anchor="w", padx=4)

        self.simple_io = tk.BooleanVar(value=False)
        ttk.Checkbutton(d, text="RDP port (simple I/O)", variable=self.simple_io).grid(
            row=4, column=0, columnspan=2, sticky="w", **pad)
        self.conn_btn = self._btn(d, "Connect", BLUE, self.do_connect_toggle)
        self.conn_btn.grid(row=2, column=2, **pad)
        self.port_cb.bind("<<ComboboxSelected>>", lambda e: self.on_port_change())

        # Unlock code: if filled, debug_on_ram=<code> is sent right after connecting
        ttk.Label(d, text="Unlock code").grid(row=3, column=0, sticky="w", **pad)
        self.unlock_var = tk.StringVar(value=os.environ.get("BAR_DEBUG_UNLOCK", ""))
        ttk.Entry(d, textvariable=self.unlock_var, show="*", width=16).grid(
            row=3, column=1, sticky="w", **pad)

        # Actions - on top so they are never cut off at 150% scaling
        a = ttk.Frame(self)
        a.pack(fill="x", padx=8)
        self.start_btn = self._btn(a, "START  (CSR -> sign -> load)", GREEN, self.do_start)
        self.start_btn.pack(side="left", padx=4, pady=4)
        self.load_btn = self._btn(a, "RETRY LOAD", GREEN, self.do_load)
        self.load_btn.pack(side="left", padx=4)
        self.load_btn.config(state="disabled")
        self.offline_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(a, text="Offline (paste CSR)", variable=self.offline_var).pack(
            side="left", padx=8)
        self._btn(a, "Encode / Decode", BLUE, self.open_tools).pack(side="right", padx=4)
        self._btn(a, "Open folder", BLUE, self.open_folder).pack(side="right", padx=4)

        # Split workflow (bar on one PC, server on another / VM)
        a2 = ttk.Frame(self)
        a2.pack(fill="x", padx=8)
        ttk.Label(a2, text="Split mode:").pack(side="left", padx=4)
        self._btn(a2, "GET CSR ONLY (copy)", BLUE, self.do_csr_only).pack(side="left", padx=4, pady=2)
        self._btn(a2, "LOAD PEM FILE TO BAR", BLUE, self.do_load_file).pack(side="left", padx=4)

        self.status_var = tk.StringVar(value="Ready")
        ttk.Label(self, textvariable=self.status_var, anchor="w").pack(fill="x", padx=12)

        # Log + PEM
        body = ttk.PanedWindow(self, orient="horizontal")
        body.pack(fill="both", expand=True, padx=8, pady=6)
        lf = ttk.LabelFrame(body, text="Log")
        self.log_txt = self._text(lf, height=20)
        self.log_txt.pack(fill="both", expand=True)
        body.add(lf, weight=3)
        pf = ttk.LabelFrame(body, text="Signed PEM")
        self.pem_txt = self._text(pf, width=66, wrap="none")
        self.pem_txt.pack(fill="both", expand=True)
        body.add(pf, weight=2)

    def _btn(self, parent, text, color, cmd):
        return tk.Button(parent, text=text, bg=color, fg="white", activebackground=color,
                         activeforeground="white", disabledforeground=FG_DIM,
                         relief="flat", padx=10, pady=3, command=cmd)

    def on_remember_toggle(self):
        self._apply_remember()

    def _apply_remember(self):
        """Store or wipe the encrypted key according to the checkbox."""
        try:
            if self.remember_var.get() and self.key_var.get().strip():
                if store_api_key(self.key_var.get().strip()):
                    self.log("API key saved for this Windows user (encrypted, DPAPI)")
            elif not self.remember_var.get():
                forget_api_key()
        except Exception as e:
            self.log(f"Could not save API key: {e}")

    def toggle_show(self):
        ch = "" if self.show_var.get() else "*"
        self.key_ent.config(show=ch)
        self.pwd_ent.config(show=ch)

    def on_env_change(self):
        for w in (self.key_lbl, self.key_ent, self.remember_cb, self.user_lbl, self.user_ent,
                  self.pwd_lbl, self.pwd_ent):
            w.grid_remove()
        if ENVIRONMENTS[self.env_var.get()]["auth"] == "key":
            self.key_lbl.grid(row=1, column=0, sticky="w", padx=6, pady=3)
            self.key_ent.grid(row=1, column=1, sticky="w", padx=6, pady=3)
            self.remember_cb.grid(row=2, column=2, sticky="w", padx=6, pady=3)
        else:
            self.user_lbl.grid(row=1, column=0, sticky="w", padx=6, pady=3)
            self.user_ent.grid(row=1, column=1, sticky="w", padx=6, pady=3)
            self.pwd_lbl.grid(row=2, column=0, sticky="w", padx=6, pady=3)
            self.pwd_ent.grid(row=2, column=1, sticky="w", padx=6, pady=3)

    # ---------- thread-safe log / UI ----------
    def log(self, msg: str):
        self.q.put(("log", f"[{datetime.now():%H:%M:%S}] {msg}"))

    def _drain_queue(self):
        try:
            while True:
                kind, val = self.q.get_nowait()
                if kind == "log":
                    self.log_txt.insert("end", val + "\n")
                    self.log_txt.see("end")
                elif kind == "status":
                    self.status_var.set(val)
                elif kind == "pem":
                    self.pem_txt.delete("1.0", "end")
                    self.pem_txt.insert("1.0", val)
                elif kind == "vsn":
                    self.vsn_var.set(val)
                elif kind == "load_enable":
                    self.load_btn.config(state="normal" if val else "disabled")
                elif kind == "call":
                    val()
                elif kind == "conn":
                    self.conn_btn.config(text="Disconnect" if val else "Connect",
                                         bg=GREEN if val else BLUE,
                                         activebackground=GREEN if val else BLUE)
        except queue.Empty:
            pass
        self.after(100, self._drain_queue)

    def run_bg(self, title, fn):
        if self.busy:
            messagebox.showinfo(APP_NAME, "Operation in progress, please wait")
            return
        self.busy = True
        self.q.put(("status", f"{title}..."))

        def worker():
            try:
                fn()
                self.q.put(("status", f"{title}: done"))
            except Exception as e:
                self.log(f"ERROR: {e}")
                msg = str(e)
                if isinstance(e, (OSError, serial.SerialException)):
                    self._drop_conn()
                if "FileNotFound" in msg or "Access is denied" in msg or "WinError 5" in msg:
                    self.log("Hint: port is busy (close it in the other terminal) or no longer present")
                if "GetOverlappedResult" in msg:
                    self.log("Hint: RDP-redirected port - tick 'RDP port (simple I/O)' and retry")
                self.q.put(("status", f"{title}: ERROR"))
            finally:
                self.busy = False
        threading.Thread(target=worker, daemon=True).start()

    # ---------- helpers ----------
    def auth_params(self) -> dict:
        """Read Tk variables on the main thread only (Tk is not thread-safe)."""
        env = self.env_var.get()
        p = {"env": env, "key": self.key_var.get().strip(),
             "user": self.user_var.get().strip(), "pwd": self.pwd_var.get()}
        if ENVIRONMENTS[env]["auth"] == "key" and not p["key"]:
            raise RuntimeError("Enter API key")
        return p

    def make_api(self, p: dict) -> Api:
        """Runs in worker thread - uses only plain values from auth_params()."""
        api = Api(p["env"], self.log)
        if api.env["auth"] == "key":
            api.set_key(p["key"])
        else:
            api.login(p["user"], p["pwd"])
        return api

    def refresh_ports(self):
        found = {p.device: p.description for p in serial.tools.list_ports.comports()}
        # RDP-redirected COM ports are not in SetupAPI scan, only in SERIALCOMM registry
        self.registry_only = set()
        for name in registry_com_ports():
            if name not in found:
                found[name] = "registry / RDP redirected"
                self.registry_only.add(name)
        vals = [f"{dev} - {desc}" for dev, desc in sorted(found.items())]
        self.port_cb["values"] = vals
        if vals and self.port_var.get() not in vals:
            self.port_var.set(vals[0])
        self.log(f"COM ports: {', '.join(found) or 'none'}")
        self.on_port_change()

    def on_port_change(self):
        """Registry-only ports are RDP-redirected: they need simple (non-overlapped) I/O."""
        p = self.port_var.get().split(" - ")[0].strip()
        self.simple_io.set(p in getattr(self, "registry_only", set()))

    def port(self) -> str:
        p = self.port_var.get().split(" - ")[0].strip()
        if not p:
            raise RuntimeError("Select COM port")
        return p

    def vsn(self) -> str:
        v = self.vsn_var.get().strip().upper()
        if not re.fullmatch(r"[A-Z0-9]{6,12}", v):
            raise RuntimeError("Enter valid VSN (e.g. S001013F)")
        return v

    # ---------- bar connection (kept open: every port open may reboot the bar) ----------
    def bar_params(self) -> dict:
        """Main thread: read port settings from Tk variables."""
        return {"port": self.port(), "sio": self.simple_io.get(),
                "unlock": self.unlock_var.get().strip()}

    def _get_bar(self, bp: dict) -> Bar:
        """Worker thread: reuse the open connection or open + settle + unlock."""
        c = self.conn
        if not (c and c.port == bp["port"] and c.simple_io == bp["sio"]):
            self._drop_conn()
            c = Bar(bp["port"], self.log, bp["sio"])
            self.conn = c
            self.q.put(("conn", True))
            if bp["sio"]:
                self.log("Waiting for bar output to settle (RDP delivers data late)...")
                c.settle(first_wait=12.0, quiet=3.0)
            else:
                c.settle(first_wait=1.5, quiet=1.0)
        if bp["unlock"] and not c.unlocked:
            c.cmd(f"debug_on_ram={bp['unlock']}", show="debug_on_ram=****",
                  timeout=self._t(c, 5))
            c.unlocked = True
        return c

    @staticmethod
    def _t(bar: Bar, base: float) -> float:
        """Longer timeouts on RDP-redirected ports."""
        return base * 3 if bar.simple_io else base

    def _drop_conn(self):
        c, self.conn = self.conn, None
        if c:
            c.close()
            self.log(f"Port {c.port} closed")
        self.q.put(("conn", False))

    def do_connect_toggle(self):
        if self.conn:
            if self.busy:
                return
            self._drop_conn()
            return
        try:
            bp = self.bar_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        self.run_bg("Connect", lambda: self._get_bar(bp))

    def on_close(self):
        self._apply_remember()
        try:
            if self.conn:
                self.conn.close()
        finally:
            self.destroy()

    # ---------- actions ----------
    def do_test(self):
        try:
            p = self.auth_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return

        def job():
            api = self.make_api(p)
            api.test()
        self.run_bg("Test", job)

    def do_read_vsn(self):
        try:
            bp = self.bar_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return

        def job():
            bar = self._get_bar(bp)
            m = VSN_RE.search(bar.cmd("get_vsn", until=OK_MARKER, timeout=self._t(bar, 8)))
            if not m:
                raise RuntimeError("VSN not found in bar answer - console locked? "
                                   "Enter Unlock code, Disconnect and retry")
            self.q.put(("vsn", m.group(1)))
            self.log(f"VSN = {m.group(1)}")
        self.run_bg("Read VSN", job)

    def _read_csr(self, bp: dict, vsn: str, legacy: bool) -> str:
        """Worker thread: talk to the bar and return clean CSR PEM."""
        bar = self._get_bar(bp)
        if legacy:
            self.log("Legacy: generating keys in slots 0..3")
            for slot in range(4):
                bar.cmd(f"{slot} generatekey", until=OK_MARKER, timeout=self._t(bar, 10))
        resp = bar.cmd(f"generatecsr {vsn} 0", until="END NEW CERTIFICATE REQUEST",
                       timeout=self._t(bar, 20))
        m = CSR_RE.search(resp)
        if not m:
            raise RuntimeError("CSR not found in bar output")
        return normalize_pem(m.group(0))

    def do_csr_only(self):
        try:
            vsn, bp = self.vsn(), self.bar_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        legacy = self.family_var.get() == "legacy"
        if not messagebox.askyesno(APP_NAME, KEY_WARNING):
            return

        def job():
            csr = self._read_csr(bp, vsn, legacy)
            save(OUT_DIR / f"{vsn}.csr", csr, self.log)

            def to_clip():
                self.clipboard_clear()
                self.clipboard_append(csr)
                messagebox.showinfo(APP_NAME, f"CSR for {vsn} copied to clipboard\n"
                                    f"and saved to {OUT_DIR / (vsn + '.csr')}\n\n"
                                    "Paste it on the VM: Offline (paste CSR) -> START")
            self.q.put(("call", to_clip))
        self.run_bg("Get CSR", job)

    def do_load_file(self):
        try:
            vsn = self.vsn()
            self.port()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        path = filedialog.askopenfilename(
            title="Select signed certificate", initialdir=str(OUT_DIR) if OUT_DIR.exists() else None,
            initialfile=f"{vsn}.pem",
            filetypes=[("Certificate", "*.pem *.crt *.txt"), ("All files", "*.*")])
        if not path:
            return
        text = Path(path).read_text(encoding="ascii", errors="replace")
        m = re.search(r"-----BEGIN CERTIFICATE-----.*?-----END CERTIFICATE-----", text, re.DOTALL)
        if not m:
            messagebox.showerror(APP_NAME, "No certificate found in the file")
            return
        cert = normalize_pem(m.group(0))
        csr_file = OUT_DIR / f"{vsn}.csr"
        if csr_file.exists():
            try:
                check_cert_matches_csr(cert, csr_file.read_text(encoding="ascii"))
            except RuntimeError as e:
                messagebox.showerror(APP_NAME, f"{Path(path).name}:\n\n{e}")
                return
        elif not messagebox.askyesno(
                APP_NAME, f"No {csr_file.name} on this PC - cannot verify that this certificate "
                          "matches the bar's key.\n\nLoad anyway?"):
            return
        if vsn not in Path(path).name.upper() and not messagebox.askyesno(
                APP_NAME, f"File name does not contain VSN {vsn}.\nLoad anyway?"):
            return
        self.pending = (vsn, cert, self.family_var.get() == "legacy")
        self.q.put(("pem", cert))
        self.do_load()

    def do_start(self):
        try:
            vsn = self.vsn()
            offline = self.offline_var.get()
            bp = None if offline else self.bar_params()
            p = self.auth_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        csr_pasted = ""
        if offline:
            csr_pasted = self.ask_text("Paste CSR", "Paste CSR PEM from the bar terminal:")
            if not csr_pasted:
                return
        legacy = self.family_var.get() == "legacy"
        msg = f"Start for {vsn}?\n\nMake sure the bar is DISCONNECTED from the cloud."
        if not offline:
            msg += "\n\n" + KEY_WARNING
        if not messagebox.askyesno(APP_NAME, msg):
            return
        self.q.put(("load_enable", False))

        def job():
            api = self.make_api(p)
            if offline:
                m = CSR_RE.search(csr_pasted)
                if not m:
                    raise RuntimeError("Pasted text is not a CSR")
                csr = normalize_pem(m.group(0))
            else:
                csr = self._read_csr(bp, vsn, legacy)
            save(OUT_DIR / f"{vsn}.csr", csr, self.log)

            cert = api.sign_csr(vsn, csr)
            save(OUT_DIR / f"{vsn}.pem", cert, self.log)
            self.q.put(("pem", cert))
            if check_cert_matches_csr(cert, csr):
                self.log("Certificate public key matches the bar's CSR - OK")
            self.pending = (vsn, cert, legacy)
            self.q.put(("load_enable", True))
            if offline:
                self.log("Offline mode: certificate ready. Connect the bar and press RETRY LOAD "
                         "(or LOAD PEM FILE TO BAR on the PC with the bar).")
                return
            self.log("Loading certificate into the bar...")
            self._load_cert(self._get_bar(bp), vsn, cert, legacy)
        self.run_bg("START", job)

    def _load_cert(self, bar: Bar, vsn: str, cert: str, legacy_first: bool) -> None:
        """Worker thread: write cert to slot 0.
        Tries line endings (CRLF first - HMI console) x both documented command
        forms ('set_crtver 0' and 'set_crtver 0 <VSN>'). The combination that
        works is saved and tried first next time."""
        st = load_settings()
        eols = list(EOL_ORDER)
        if st.get("eol") in eols:
            eols.remove(st["eol"])
            eols.insert(0, st["eol"])
        forms = [legacy_first, not legacy_first]
        if st.get("form") in ("plain", "vsn"):
            forms = [st["form"] == "vsn", st["form"] != "vsn"]
        tried = []
        for eol in eols:
            for legacy in forms:
                lines = build_bar_lines(vsn, cert, legacy)
                resp = bar.send_block(lines, eol, until=(OK_MARKER, ERR_MARKER),
                                      timeout=self._t(bar, 10))
                if OK_MARKER in resp and ERR_MARKER not in resp:
                    save(OUT_DIR / f"{vsn}_bar.txt",
                         EOL_MODES[eol][0].join(lines) + EOL_MODES[eol][1], self.log)
                    save_settings({"eol": eol, "form": "vsn" if legacy else "plain"})
                    self.log(f"SUCCESS: '{lines[0]}' with {eol} line endings -> {OK_MARKER}")
                    self.q.put(("call", lambda: messagebox.showinfo(
                        APP_NAME, f"Certificate loaded into {vsn}: CMD EXECUTE OK\n\n"
                                  f"Command: {lines[0]}   Line endings: {eol}\n\n"
                                  "Next: cloud registration per the cloud doc.")))
                    return
                tried.append(f"{lines[0]} [{eol}]")
                self.log(f"Rejected: '{lines[0]}' [{eol}] - trying next variant...")
                bar._read(None, 1.5)   # let leftover output drain before the next try
        raise RuntimeError("Bar rejected the certificate in every variant: " + "; ".join(tried)
                           + ". Send the exact file/terminal settings that worked to compare.")

    def do_load(self):
        if not self.pending:
            messagebox.showinfo(APP_NAME, "No signed certificate yet - press START")
            return
        try:
            bp = self.bar_params()
        except Exception as e:
            messagebox.showerror(APP_NAME, str(e))
            return
        vsn, cert, legacy = self.pending
        if not messagebox.askyesno(APP_NAME, f"Write certificate for {vsn} to bar on {bp['port']}?"):
            return

        def job():
            csr_file = OUT_DIR / f"{vsn}.csr"
            if csr_file.exists():
                check_cert_matches_csr(cert, csr_file.read_text(encoding="ascii"))
            self._load_cert(self._get_bar(bp), vsn, cert, legacy)
        self.run_bg("Load", job)

    def open_folder(self):
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        if sys.platform == "win32":
            os.startfile(OUT_DIR)
        else:
            subprocess.Popen(["xdg-open", str(OUT_DIR)])

    # ---------- dialogs ----------
    def ask_text(self, title, prompt) -> str:
        win = self._toplevel(title)
        win.transient(self)
        ttk.Label(win, text=prompt).pack(anchor="w", padx=8, pady=4)
        txt = self._text(win, width=70, height=18)
        txt.pack(fill="both", expand=True, padx=8)
        result = {"v": ""}

        def ok():
            result["v"] = txt.get("1.0", "end")
            win.destroy()
        self._btn(win, "OK", GREEN, ok).pack(pady=6)
        win.grab_set()
        self.wait_window(win)
        return result["v"].strip()

    def open_tools(self):
        win = self._toplevel("Base64 Encode / Decode")
        win.minsize(700, 450)
        ttk.Label(win, text="Input").pack(anchor="w", padx=8)
        src = self._text(win, height=10)
        src.pack(fill="both", expand=True, padx=8)
        bf = ttk.Frame(win)
        bf.pack(pady=4)
        ttk.Label(win, text="Output").pack(anchor="w", padx=8)
        dst = self._text(win, height=10)
        dst.pack(fill="both", expand=True, padx=8, pady=(0, 8))

        def run(fn):
            try:
                out = fn(src.get("1.0", "end"))
            except Exception as e:
                out = f"ERROR: {e}"
            dst.delete("1.0", "end")
            dst.insert("1.0", out)

        def copy():
            win.clipboard_clear()
            win.clipboard_append(dst.get("1.0", "end").strip())
        self._btn(bf, "ENCODE (PEM -> base64)", BLUE,
                  lambda: run(lambda s: b64_encode_text(normalize_pem(s)))).pack(side="left", padx=4)
        self._btn(bf, "DECODE (base64 -> PEM)", BLUE,
                  lambda: run(b64_decode_text)).pack(side="left", padx=4)
        self._btn(bf, "Copy output", GREEN, copy).pack(side="left", padx=4)


if __name__ == "__main__":
    set_app_id()
    App().mainloop()
