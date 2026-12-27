"""Check or refresh a result manifest from the Git index, never the working files."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import ast
import io

root = Path(__file__).resolve().parents[1]
tree = ast.parse((root / "verify.py").read_text(encoding="utf8"))
projects = ast.literal_eval(next(n.value for n in tree.body if isinstance(n, ast.Assign)
                                 and getattr(n.targets[0], "id", "") == "projects"))

def git(*args):
    return subprocess.check_output(["git", "-C", str(root), *args])

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("id", choices=projects)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
slug, lib, _ = projects[args.id]
manifest = f"preprints/{slug}/SHA256SUMS"
target = root / manifest
files = []
for folder in (f"computational/{slug}", f"lean/AutonomousMath/{lib}",
               f"preprints/{slug}", f"research_notes/{slug}"):
    entries = git("ls-files", "--stage", "-z", "--", folder + "/").split(b"\0")
    if not entries[0]:
        raise SystemExit("Missing staged directory " + folder)
    for entry in sorted(entries[:-1], key=lambda x: x.split(b"\t", 1)[1].decode().casefold().split("/")):
        meta, name = entry.decode("utf8").split("\t", 1)
        mode, oid, stage = meta.split()
        if mode not in ("100644", "100755") or stage != "0" or any(c in name for c in "\r\n"):
            raise SystemExit("Review index entry " + repr(name))
        if name == manifest:
            continue
        files.append((name, oid))
batch = subprocess.run(["git", "-C", str(root), "cat-file", "--batch"],
                       input="".join(oid + "\n" for _, oid in files).encode(),
                       stdout=subprocess.PIPE, check=True)
stream = io.BytesIO(batch.stdout)
rows = []
for name, oid in files:
    obj, kind, size = stream.readline().decode().split()
    if obj != oid or kind != "blob":
        raise SystemExit("Unexpected Git object for " + name)
    digest = hashlib.sha256(stream.read(int(size))).hexdigest()
    if stream.read(1) != b"\n":
        raise SystemExit("Truncated Git object for " + name)
    rows.append(f"{digest}  {name}\n")
data = "".join(rows).encode("utf8")
if target.is_symlink() or not target.resolve().is_relative_to(root):
    raise SystemExit("Unsafe manifest path")
if args.write:
    if target.exists() and git("diff", "--name-only", "--", manifest):
        raise SystemExit("Review and stage or preserve existing manifest edits first")
    target.write_bytes(data)
elif not target.exists() or target.read_bytes() != data:
    raise SystemExit("Manifest differs from staged content. Inspect changes before --write.")
print(args.id, len(rows), "files", "written" if args.write else "match")
