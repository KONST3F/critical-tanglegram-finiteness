"""Build the Lean proof and audit its transitive axioms."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def audit_sources():
    sources = [*ROOT.glob("*.lean"), *ROOT.glob("Critical/**/*.lean"),
               *ROOT.glob("Tanglegrams/**/*.lean")]
    for path in sorted(sources):
        relative = path.relative_to(ROOT)
        text = path.read_text(encoding="utf-8")
        statements = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        statements = re.sub(r"--[^\n]*", "", statements)
        if re.search(r"\b(?:sorry|admit|axiom)\b", statements):
            raise SystemExit(f"Unexpected proof hole or axiom in {relative}")


def offline_options(package_directory):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    entries = []
    for dependency in manifest["packages"]:
        directory = package_directory.resolve() / dependency["name"]
        if not (directory / dependency["configFile"]).is_file():
            raise SystemExit(f"Local dependency is missing: {dependency['name']}")
        entry = {
            key: dependency[key]
            for key in ("name", "scope", "configFile", "manifestFile", "inherited")
        }
        entries.append(dict(entry, type="path", dir=directory.as_posix()))
    target = ROOT / ".lake" / "offline-packages.json"
    target.parent.mkdir(exist_ok=True)
    target.write_text(
        json.dumps({"version": manifest["version"], "packages": entries}),
        encoding="utf-8",
    )
    return ["--packages=.lake/offline-packages.json", "--no-cache"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, help="directory with the pinned packages already present")
    args = parser.parse_args()
    audit_sources()
    options = offline_options(args.packages) if args.packages else []
    subprocess.run(["lake", *options, "build"], cwd=ROOT, check=True)
    audit = subprocess.run(
        ["lake", *options, "env", "lean", "Verify.lean"],
        cwd=ROOT,
        check=True,
        stdout=subprocess.PIPE,
        encoding="utf-8",
    ).stdout
    sys.stdout.reconfigure(encoding="utf-8")
    print(audit, end="")
    requested = set(re.findall(r"^#print axioms (\S+)", (ROOT / "Verify.lean").read_text(encoding="utf-8"), re.M))
    audited = set()
    for name, axioms in re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", audit, re.M):
        used = set(axioms.split(", ")) if axioms else set()
        if used - ALLOWED_AXIOMS:
            raise SystemExit(f"{name} uses unexpected axioms: {', '.join(sorted(used - ALLOWED_AXIOMS))}")
        audited.add(name)
    if not requested or requested != audited:
        raise SystemExit(f"Unexpected axiom report: missing {sorted(requested - audited)}")


if __name__ == "__main__":
    main()
