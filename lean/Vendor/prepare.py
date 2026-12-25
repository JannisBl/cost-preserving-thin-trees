#!/usr/bin/env python3
"""Check the Lean sources used by Lake or reconstruct the pinned upstream subset."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / ".lake"
FIELD = "SmoothedSDP/SlackCostField.lean"
RATIONAL = "SmoothedSDP/RationalInput.lean"
SIZE = "SmoothedSDP/PerturbedSize.lean"


def subset(root):
    # Keep the upstream definitions and proofs, skipping the import of
    # the entire smoothed-analysis development used in other SDP results.
    points = (root / RATIONAL).read_text().splitlines(keepends=True)[17:50]
    sizes = (root / SIZE).read_text().splitlines(keepends=True)[18:21]
    return "".join(points + ["\n"] + sizes)


def digest(root, paths, *, deployed=False):
    value = hashlib.sha256()
    for name in paths:
        file = root / name
        if deployed:
            if name.startswith("Cslib/"):
                file = CACHE / "packages" / "cslib" / name
            elif name.startswith("SmoothedSDP/"):
                file = CACHE / "build" / "ported" / "PortedSDP" / Path(name).name
        value.update(name.encode() + b"\0")
        value.update(hashlib.sha256(file.read_bytes()).digest())
    return value.hexdigest()


def checkout(root, pin, paths):
    root.mkdir(parents=True, exist_ok=True)

    def git(*args, **kwargs):
        return subprocess.run(["git", "-C", root, *args], check=True, text=True, **kwargs)

    git("init", "-q")
    git("remote", "add", "origin", pin["url"])
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:none")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none",
        "origin", pin["commit"])
    git("sparse-checkout", "set", "--no-cone", "--stdin",
        input="".join("/" + name + "\n" for name in paths))
    git("checkout", "--quiet", "--detach", pin["commit"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="verify the sources actually used by Lake, without fetching anything")
    parser.add_argument("--sources", type=Path, help="reuse local pinned source directories")
    parser.add_argument("--output", type=Path, default=CACHE / "verified")
    args = parser.parse_args()
    dest = args.output.resolve()
    lock = json.loads((HERE / "sources.json").read_text())
    paths = (HERE / "modules.txt").read_text().splitlines()
    if args.check:
        try:
            actual = digest(HERE / "src", paths, deployed=True)
        except FileNotFoundError as e:
            raise SystemExit(f"Missing {e.filename}. Run lake build first.") from e
        if actual != lock["module_sha256"]:
            raise SystemExit("Lake's external Lean sources differ from the pinned module set")
        print(f"Checked {len(paths)} external source files used by Lake.")
        return
    if all((dest / p).is_file() for p in paths):
        if digest(dest, paths) == lock["sha256"]:
            print(f"Checked {len(paths)} pinned external source files.")
            return
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as work:
        stage = Path(work) / "verified"
        for name, pin in lock["packages"].items():
            files = [p for p in paths if p.split("/")[0].removesuffix(".lean") == name]
            prefix = pin.get("prefix", "")
            originals = files + ([RATIONAL, SIZE] if FIELD in files else [])
            repo = (args.sources or Path(work)) / pin["directory"]
            if not args.sources:
                print("Fetching", name, pin["commit"], flush=True)
                checkout(repo, pin, [prefix + f for f in originals])
            root = repo / prefix
            if digest(root, originals) != pin["sha256"]:
                raise SystemExit(f"Unexpected source contents in {root}")
            for p in files:
                target = stage / p
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(root / p, target)
            if FIELD in files:
                target = stage / FIELD
                target.write_text(target.read_text().replace("import SmoothedSDP.PerturbedSize",
                    "import SmoothedSDP.PerturbedSize\n" + subset(root), 1))
        with (HERE / "lean-4.38.patch").open() as patch:
            subprocess.run(["patch", "-s", "-p1", "--fuzz=0"], stdin=patch, cwd=stage, check=True)
        if digest(stage, paths) != lock["sha256"]:
            raise SystemExit("Patched source checksum failed")
        for p in paths:
            if (dest / p).exists() and (dest / p).read_bytes() != (stage / p).read_bytes():
                raise SystemExit(f"Refusing to overwrite different source file {dest / p}")
        for p in paths:
            if not (dest / p).exists():
                (dest / p).parent.mkdir(parents=True, exist_ok=True)
                (stage / p).replace(dest / p)
    print(f"Prepared {len(paths)} external Lean modules in {dest}.")


if __name__ == "__main__":
    main()
