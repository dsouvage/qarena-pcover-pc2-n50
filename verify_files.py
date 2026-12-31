"""Check the archived files, without running any code from the archive."""
import hashlib
import json
import sys
from pathlib import Path
from zipfile import ZipFile

base = Path(__file__).resolve().parent
proof = base / "proof"
meta = json.loads((base / "manifest.json").read_text(encoding="utf-8"))


def fingerprint(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python verify_files.py [original-archive.zip]")
    if len(sys.argv) == 2:
        path = Path(sys.argv[1])
        require(fingerprint(path.read_bytes()) == meta["archive"], "Unexpected ZIP digest or size")
        with ZipFile(path) as archive:
            entries = [info for info in archive.infolist() if not info.is_dir()]
            zipped = {i.filename: fingerprint(archive.read(i)) for i in entries}
            require(len(entries) == len(zipped), "Duplicate file in ZIP")
            require(zipped == meta["files"], "ZIP and recorded list differ")
        print("Original QArena ZIP matches the manifest.")
    for name, expected in meta["files"].items():
        p = proof / name
        require(p.is_file() and not p.is_symlink(), "Missing file or symlink: " + name)
        require(fingerprint(p.read_bytes()) == expected, "Changed file: " + name)
    print("Verified", len(meta["files"]), "archived files. Follow the guide to check the proof.")


if __name__ == "__main__":
    main()
