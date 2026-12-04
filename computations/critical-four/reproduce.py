"""Rebuild the finite checks with GNU C++20. No third-party Python packages."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")
BASE = Path(__file__).resolve().parent
OUT = BASE / "build"
# raw rows, centres with surviving lists, lists, actual gluings
EXPECT = {
    5: (0, 0, 0, 0),
    6: (18, 0, 0, 0),
    7: (1172, 29, 127, 5715),
    8: (9794, 252, 1505, 64305),
    9: (28559, 158, 2302, 91890),
    10: (61313, 82, 2616, 117720),
    11: (37266, 0, 0, 0),
}
HIST = [
    20507300,
    13129236,
    1481728,
    3487644,
    3193636,
    2777118,
    2225056,
    1376652,
    690702,
    277540,
    68380,
    9949,
    799,
    6,
]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--threads", type=int, default=3)
parser.add_argument("--compiler", default="g++")
parser.add_argument(
    "--reuse-centres",
    type=Path,
    help="directory of c5.txt through c11.txt, skips generating those files",
)
parser.add_argument(
    "--part", choices=["all", "critical", "dimension", "quartets"], default="all"
)
args = parser.parse_args()
assert args.threads >= 1
OUT.mkdir(exist_ok=True)
os.environ.update(TEMP=str(OUT), TMP=str(OUT), TMPDIR=str(OUT))
compiler = shutil.which(args.compiler)
if not compiler:
    raise SystemExit("GNU g++ not found")
compiler = Path(compiler).resolve()
os.environ["PATH"] = str(compiler.parent) + os.pathsep + os.environ["PATH"]


def run(*cmd, **kw):
    print("+", *cmd, flush=True)
    return subprocess.run([str(v) for v in cmd], check=True, cwd=OUT, **kw)


def exe(name):
    return OUT / (name + (".exe" if os.name == "nt" else ""))


def compile_one(name):
    run(
        compiler,
        "-std=c++20",
        "-O3",
        "-march=native",
        "-fopenmp",
        BASE / (name + ".cpp"),
        "-o",
        exe(name),
    )


def centres(n):
    path = OUT / f"c{n}.txt"
    if args.reuse_centres:
        old = (args.reuse_centres / path.name).resolve()
        if path.resolve() != old:
            shutil.copyfile(old, path)
    else:
        with path.open("wb") as f:
            run(exe("generate"), n, args.threads, stdout=f)
    with path.open() as f:
        assert sum(1 for _ in f) == EXPECT[n][0], n
    return path


def critical(n, path):
    log = OUT / f"strong{n}.txt"
    with path.open("rb") as f, log.open("wb") as g:
        run(exe("screen"), args.threads, n + 4, stdin=f, stdout=g)
    rows = [s.split() for s in log.read_text().splitlines()]
    assert all(len(row) == 6 for row in rows)
    assert (len({row[0] for row in rows}), len(rows)) == EXPECT[n][1:3], n
    res = run(exe("amalgamate"), path, log, capture_output=True, text=True)
    print(res.stderr, flush=True)
    assert (
        not res.stdout
        and res.stderr.strip()
        == f"lists {len(rows)} trees {EXPECT[n][3]} pair-pass 0 full-pass 0"
    )


def dimension():
    with (OUT / "combined.txt").open("wb") as g:
        for n in EXPECT:
            with (OUT / f"c{n}.txt").open("rb") as f:
                shutil.copyfileobj(f, g)
    with (OUT / "combined.txt").open("rb") as f:
        output = run(
            exe("dimension"), args.threads, stdin=f, stdout=subprocess.PIPE, text=True
        ).stdout
    print(output)
    hist = {
        int(s.split()[0]): int(s.split()[1])
        for s in output.splitlines()
        if not s.startswith("minimum")
    }
    assert hist == dict(enumerate(HIST, -2))


run(sys.executable, "-B", BASE / "small.py")
if args.part != "quartets":
    compile_one("audit")
    if not args.reuse_centres:
        compile_one("generate")
    if args.part != "dimension":
        compile_one("screen")
        compile_one("amalgamate")
    for n in EXPECT:
        path = centres(n)
        with path.open("rb") as source:
            run(exe("audit"), stdin=source)
        if args.part != "dimension":
            critical(n, path)
    if args.part != "dimension":
        run(sys.executable, "-B", BASE / "direct.py", OUT)
    if args.part != "critical":
        compile_one("dimension")
        dimension()
if args.part in ("all", "quartets"):
    compile_one("quartets")
    for extra, expected in [([], 159466), (["component"], 186883)]:
        result = run(exe("quartets"), 6, *extra, stderr=subprocess.PIPE, text=True)
        print(result.stderr, flush=True)
        assert result.stderr.strip().endswith(f" total {expected}")
print("Requested checks passed.")
