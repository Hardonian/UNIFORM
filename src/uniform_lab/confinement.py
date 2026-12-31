"""Execute external tools in disposable directories with bounded lifetime."""

import ctypes
import math
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any


def run(command: list[str], *, timeout: float, **kwargs: Any) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as directory:
        env = dict(os.environ, TMP=directory, TEMP=directory, TMPDIR=directory)
        env["PYTHONPATH"] = str(Path(__file__).resolve().parents[1])
        args = [
            sys.executable,
            "-I",
            str(Path(__file__).resolve()),
            str(math.ceil(timeout)),
            *command,
        ]
        return subprocess.run(args, cwd=directory, env=env, timeout=timeout, **kwargs)


def _windows() -> None:
    # Extended job information layout for 64-bit Windows. Closing the wrapper's
    # only job handle on timeout also terminates its descendants.
    if ctypes.sizeof(ctypes.c_void_p) != 8:
        raise RuntimeError("64-bit Windows required")
    kernel = ctypes.WinDLL("kernel32")
    kernel.CreateJobObjectW.restype = ctypes.c_void_p
    job = ctypes.c_void_p(kernel.CreateJobObjectW(None, None))
    limits = ctypes.create_string_buffer(144)
    ctypes.c_uint32.from_buffer(limits, 16).value = 0x2200
    ctypes.c_uint64.from_buffer(limits, 120).value = 2 << 30
    if not (
        job
        and kernel.SetInformationJobObject(job, 9, limits, 144)
        and kernel.AssignProcessToJobObject(job, ctypes.c_void_p(-1))
    ):
        raise ctypes.WinError()


def _exec(command: list[str], seconds: int) -> None:
    if sys.platform == "win32":
        _windows()
        raise SystemExit(subprocess.call(command))
    import resource

    resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))
    resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
    if sys.platform == "darwin":
        command = [
            "/usr/bin/sandbox-exec",
            "-p",
            "(version 1)(allow default)(deny network*)",
            *command,
        ]
    else:
        sec = ctypes.CDLL("libseccomp.so.2")
        sec.seccomp_init.restype = ctypes.c_void_p
        ctx = ctypes.c_void_p(sec.seccomp_init(0x7FFF0000))
        if not ctx:
            raise RuntimeError("seccomp init failed")
        for name in (b"socket", b"connect", b"io_uring_setup"):
            nr = sec.seccomp_syscall_resolve_name(name)
            if nr < 0 or sec.seccomp_rule_add(ctx, 0x50001, nr, 0):
                raise RuntimeError("seccomp rule failed")
        if sec.seccomp_load(ctx):
            raise RuntimeError("seccomp load failed")
    os.execvp(command[0], command)


if __name__ == "__main__":
    _exec(sys.argv[2:], int(sys.argv[1]))
