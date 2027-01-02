"""Execute external tools in disposable directories with bounded lifetime."""

import ctypes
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
            str(int(timeout) + 1),
            *command,
        ]
        if sys.platform == "darwin":
            return _monitored(args, timeout, cwd=directory, env=env, **kwargs)
        if sys.platform != "win32":
            return subprocess.run(args, cwd=directory, env=env, timeout=timeout, **kwargs)
        import uuid

        user = ctypes.WinDLL("userenv")
        name = "Uniform.Solver." + uuid.uuid4().hex
        sid = ctypes.c_void_p()
        status = user.CreateAppContainerProfile(name, name, name, None, 0, ctypes.byref(sid))
        if status:
            raise OSError(f"AppContainer setup failed: {status}")
        ctypes.WinDLL("advapi32").FreeSid(sid)
        env["UNIFORM_PROFILE"] = name
        try:
            return subprocess.run(args, cwd=directory, env=env, timeout=timeout, **kwargs)
        finally:
            user.DeleteAppContainerProfile(name)


def _monitored(args: list[str], timeout: float, **kwargs: Any) -> subprocess.CompletedProcess[str]:
    """Bound a Darwin process group by sampled resident memory and elapsed time."""
    import signal
    import time
    from contextlib import suppress
    from datetime import timedelta

    if sys.platform == "win32":
        raise RuntimeError("requires POSIX process groups")
    check = kwargs.pop("check", False)
    data = kwargs.pop("input", None)
    if data is not None:
        kwargs["stdin"] = subprocess.PIPE
    if kwargs.pop("capture_output", False):
        kwargs.update(stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    interval = timedelta(milliseconds=100).total_seconds()
    end = time.monotonic() + timeout
    with subprocess.Popen(args, start_new_session=True, **kwargs) as proc:
        try:
            while True:
                remaining = end - time.monotonic()
                if remaining <= 0:
                    raise subprocess.TimeoutExpired(args, timeout)
                try:
                    out, err = proc.communicate(data, timeout=min(interval, remaining))
                    break
                except subprocess.TimeoutExpired:
                    data = None
                    stats = subprocess.check_output(
                        ["/bin/ps", "-axo", "pgid=,rss="], text=True, timeout=2
                    )
                    if _group_kib(stats, proc.pid) > 2 << 20:
                        raise OSError("solver group exceeded memory limit") from None
        finally:
            with suppress(ProcessLookupError):
                os.killpg(proc.pid, signal.SIGKILL)
        result = subprocess.CompletedProcess(args, proc.returncode, out, err)
        if check:
            result.check_returncode()
        return result


def _group_kib(stats: str, group: int) -> int:
    return sum(
        int(kib) for pid, kib in (line.split() for line in stats.splitlines()) if int(pid) == group
    )


def _windows(seconds: int) -> None:
    # Extended job information layout for 64-bit Windows. Closing the wrapper's
    # only job handle on timeout also terminates its descendants.
    if ctypes.sizeof(ctypes.c_void_p) != 8:
        raise RuntimeError("64-bit Windows required")
    if sys.platform != "win32":
        raise RuntimeError("requires Windows")
    kernel = ctypes.WinDLL("kernel32")
    kernel.CreateJobObjectW.restype = ctypes.c_void_p
    job = ctypes.c_void_p(kernel.CreateJobObjectW(None, None))
    limits = ctypes.create_string_buffer(144)
    ctypes.c_int64.from_buffer(limits, 8).value = seconds * 10_000_000
    ctypes.c_uint32.from_buffer(limits, 16).value = 0x2204
    ctypes.c_uint64.from_buffer(limits, 120).value = 2 << 30
    if not (
        job
        and kernel.SetInformationJobObject(job, 9, limits, 144)
        and kernel.AssignProcessToJobObject(job, ctypes.c_void_p(-1))
    ):
        raise ctypes.WinError()


def _exec(command: list[str], seconds: int) -> None:
    if sys.platform == "win32":
        _windows(seconds)
        import runpy

        launch = runpy.run_path(str(Path(__file__).with_name("windows_box.py")))["launch"]
        raise SystemExit(launch(command))
    import resource

    resource.setrlimit(resource.RLIMIT_CPU, (seconds, seconds))
    # Darwin rejects rlimit changes on hosted runners. The parent also
    # monitors the group's resident memory there, including descendants.
    memory_limit = getattr(resource, "RLIMIT_AS", resource.RLIMIT_RSS)
    soft, hard = resource.getrlimit(memory_limit)
    limit = min([2 << 30, *(v for v in (soft, hard) if v != resource.RLIM_INFINITY)])
    try:
        resource.setrlimit(memory_limit, (limit, limit))
    except (OSError, ValueError):
        if sys.platform != "darwin":
            raise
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
