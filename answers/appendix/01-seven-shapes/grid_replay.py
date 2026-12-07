"""Build and call the optional native grid replay kernel."""
import ctypes
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import numpy as np


def _build(source):
    if os.name == "nt":
        compiler = shutil.which("cl")
        setup = None
        if compiler is None:
            vswhere = (Path(os.environ["ProgramFiles(x86)"]) /
                       "Microsoft Visual Studio/Installer/vswhere.exe")
            if not vswhere.is_file():
                raise RuntimeError("找不到 Visual Studio C++ Build Tools")
            found = subprocess.check_output(
                [str(vswhere), "-latest", "-products", "*", "-requires",
                 "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
                 "-property", "installationPath"],
                text=True,
            ).strip()
            if not found:
                raise RuntimeError("找不到 Visual Studio 的 x64 C++ 编译器")
            setup = Path(found) / "VC/Auxiliary/Build/vcvars64.bat"
        suffix = ".dll"
        flags = ["/nologo", "/std:c++20", "/O2", "/EHsc", "/LD", "grid_replay.cpp",
                 "/link", "/OUT:grid_replay.dll"]
    else:
        compiler = shutil.which("g++") or shutil.which("clang++")
        if compiler is None:
            raise RuntimeError("找不到 g++ 或 clang++")
        suffix = ".so"
        flags = ["-std=c++20", "-O3", "-fPIC", "-shared", "grid_replay.cpp", "-o",
                 "grid_replay.so"]

    content = source.read_bytes()
    key = hashlib.sha256(content + repr((compiler, flags)).encode()).hexdigest()[:20]
    cache = Path(tempfile.gettempdir()) / "seven-shapes-grid-replay"
    cache.mkdir(exist_ok=True)
    library = cache / (key + suffix)
    if library.is_file():
        return library
    with tempfile.TemporaryDirectory(dir=cache) as folder:
        work = Path(folder)
        (work / source.name).write_bytes(content)
        if os.name == "nt" and setup is not None:
            batch = work / "build.cmd"
            batch.write_text('@echo off\ncall "%SEVEN_SHAPES_VCVARS%" >nul\n'
                             'if errorlevel 1 exit /b 1\ncl ' + " ".join(flags) + "\n")
            env = dict(os.environ, SEVEN_SHAPES_VCVARS=str(setup))
            subprocess.run(["cmd.exe", "/d", "/c", batch.name], cwd=work, env=env, check=True)
        else:
            subprocess.run([compiler, *flags], cwd=work, check=True)
        artifact = work / ("grid_replay" + suffix)
        try:
            os.replace(artifact, library)
        except PermissionError:
            if not library.is_file():
                raise
    return library


def pack(domains):
    offsets = np.array([0, *np.cumsum([len(d) for d in domains])], dtype=np.int64)
    return np.concatenate(tuple(domains), axis=0), offsets


class GridReplay:
    def __init__(self, project_rows=True):
        self.project_rows = project_rows
        self.library = ctypes.CDLL(str(_build(Path(__file__).with_suffix(".cpp"))))
        self.kernel = self.library.grid_replay
        p = ctypes.c_void_p
        self.kernel.argtypes = [
            p, ctypes.c_int, ctypes.c_int, p, p, p, ctypes.c_int64, ctypes.c_uint, p, p, p,
            ctypes.c_int,
        ]
        self.kernel.restype = ctypes.c_int

    def check(self, domains, bands, tasks, fixed=0, allowed=None, project=True):
        rows, offsets = domains
        assert bands.dtype == np.int16 and bands.flags.c_contiguous
        # Native grid bands and cached shifted bounds both fit in int16.
        assert (bands.shape[2]-1)//2 <= 1800
        assert tasks.dtype == np.int64 and tasks.flags.c_contiguous
        result = np.empty(len(tasks), dtype=np.uint8)
        allowed_rows, allowed_offsets = (None, None) if allowed is None else (
            a.ctypes.data for a in allowed
        )
        status = self.kernel(bands.ctypes.data, bands.shape[0], (bands.shape[2]-1)//2,
                             rows.ctypes.data, offsets.ctypes.data, tasks.ctypes.data,
                             len(tasks), fixed, allowed_rows, allowed_offsets, result.ctypes.data,
                             self.project_rows and project)
        if status:
            raise RuntimeError("C++ grid replay failed")
        return result
