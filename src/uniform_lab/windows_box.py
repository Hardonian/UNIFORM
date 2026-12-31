"""Windows solver launcher. No network capabilities, no grants on original files."""

import ctypes as c
import os
import shutil
import subprocess
import sys
from pathlib import Path


def _stage(command: list[str]) -> tuple[list[str], Path | None]:
    """Only private copies receive permissions. No persistent ACL changes."""
    root = Path.cwd()
    source = Path(command[0]).resolve()
    args = command.copy()
    if source == Path(sys.executable).resolve():
        base = Path(sys.base_prefix)
        for dll in base.glob("*.dll"):
            shutil.copyfile(dll, root.joinpath(dll.name))
        for folder in ("DLLs", "Lib"):
            shutil.copytree(
                base.joinpath(folder),
                root.joinpath(folder),
                ignore=shutil.ignore_patterns(
                    "site-packages",
                    "__pycache__",
                    "test",
                    "tests",
                    "idlelib",
                    "ensurepip",
                    "tkinter",
                ),
            )
        source = base / "python.exe"
        if args[1:3] == ["-m", "uniform_lab.lp_worker"]:
            packages = ["highspy", "highspy.libs", "numpy", "numpy.libs"]
        elif args[1:3] == ["-m", "uniform_lab.solver_worker"]:
            solver = args[4]
            if solver not in ("z3", "cvc5"):
                raise ValueError("unexpected binding")
            packages = [solver, solver + ".libs"]
        else:
            packages = []
        if packages:
            shutil.copytree(
                Path(__file__).parent,
                root / "uniform_lab",
                ignore=shutil.ignore_patterns("__pycache__", "web"),
            )
            for package in packages:
                src = next(
                    (Path(p) / package for p in sys.path if (Path(p) / package).is_dir()), None
                )
                if src:
                    shutil.copytree(
                        src,
                        root.joinpath(package),
                        ignore=shutil.ignore_patterns("__pycache__", "include"),
                    )
    args[0] = str(root.joinpath(source.name))
    shutil.copyfile(source, args[0])
    output = None
    for i, arg in enumerate(args[1:], 1):
        if len(arg) > 30000 or not os.path.isabs(arg):
            continue
        path = Path(arg)
        if source.stem.lower() == "cadical" and i == len(args) - 1 and not path.exists():
            output = path
            args[i] = str(root / "result.drat")
        elif path.is_file():
            target = root.joinpath(f"input{i}{path.suffix}")
            shutil.copyfile(path, target)
            args[i] = str(target)
    return args, output


def launch(command: list[str]) -> int:
    if sys.platform != "win32" or c.sizeof(c.c_void_p) != 8:
        raise RuntimeError("requires Windows x64")
    kernel = c.WinDLL("kernel32", use_last_error=True)
    user = c.WinDLL("userenv", use_last_error=True)
    adv = c.WinDLL("advapi32", use_last_error=True)
    ptr = c.c_void_p
    sid = ptr()
    if user.DeriveAppContainerSidFromAppContainerName(os.environ["UNIFORM_PROFILE"], c.byref(sid)):
        raise OSError("could not derive sandbox SID")
    text = c.c_wchar_p()
    if not adv.ConvertSidToStringSidW(sid, c.byref(text)):
        raise c.WinError(c.get_last_error())
    subprocess.run(
        [
            str(Path(os.environ["SystemRoot"]) / "System32" / "icacls.exe"),
            str(Path.cwd()),
            "/grant",
            "*" + str(text.value) + ":(OI)(CI)M",
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    args, output = _stage(command)
    # SECURITY_CAPABILITIES with no capabilities. Launch directly inside the
    # AppContainer so there is no interval with an unrestricted solver token.
    caps = (ptr * 3)(sid, None, None)
    size = c.c_size_t()
    kernel.InitializeProcThreadAttributeList(None, 1, 0, c.byref(size))
    attrs = c.create_string_buffer(size.value)
    if not kernel.InitializeProcThreadAttributeList(attrs, 1, 0, c.byref(size)):
        raise c.WinError(c.get_last_error())
    if not kernel.UpdateProcThreadAttribute(
        attrs, 0, 0x20009, c.byref(caps), c.sizeof(caps), None, None
    ):
        raise c.WinError(c.get_last_error())
    # STARTUPINFOEXW and PROCESS_INFORMATION on 64-bit Windows.
    si = c.create_string_buffer(112)
    c.c_uint32.from_buffer(si).value = c.sizeof(si)
    c.c_uint32.from_buffer(si, 60).value = 0x100
    kernel.GetStdHandle.restype = ptr
    for offset, index in [(80, -10), (88, -11), (96, -12)]:
        handle = kernel.GetStdHandle(index)
        if handle:
            kernel.SetHandleInformation(ptr(handle), 1, 1)
            ptr.from_buffer(si, offset).value = handle
    ptr.from_buffer(si, 104).value = c.addressof(attrs)
    pi = c.create_string_buffer(24)
    cmd = c.create_unicode_buffer(subprocess.list2cmdline(args))
    env = {
        k: os.environ[k]
        for k in (
            "SystemRoot",
            "TEMP",
            "TMP",
            "LOCALAPPDATA",
            "APPDATA",
            "USERPROFILE",
            "WINDIR",
            "ProgramData",
            "ProgramFiles",
            "SystemDrive",
        )
        if k in os.environ
    }
    env.update(PATH=str(Path.cwd()), PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    block = c.create_unicode_buffer("\0".join(f"{k}={v}" for k, v in sorted(env.items())) + "\0")
    if not kernel.CreateProcessW(
        args[0], cmd, None, None, True, 0x08080400, block, str(Path.cwd()), c.byref(si), c.byref(pi)
    ):
        raise c.WinError(c.get_last_error())
    process = ptr.from_buffer(pi)
    kernel.CloseHandle(ptr.from_buffer(pi, 8))
    kernel.WaitForSingleObject(process, -1)
    code = c.c_uint32()
    if not kernel.GetExitCodeProcess(process, c.byref(code)):
        raise c.WinError(c.get_last_error())
    kernel.CloseHandle(process)
    if output and code.value == 20:
        with output.open("xb") as stream:
            stream.write(Path("result.drat").read_bytes())
    return code.value
