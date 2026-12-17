"""Verify the original journal distribution against a reconstructed scratch copy.

Run with python -I -B compare_sources.py INPUT SCRATCH. INPUT contains
submission and author-materials. SCRATCH/verification is extracted from
verification.zip. First run read_lean.py and make_full.py in that copy.
No Lean code is executed.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re
import sys
from zipfile import ZipFile


def digest(buf):
    return sha256(buf).hexdigest()


def read_manifest(body):
    entries = {}
    for row in body.decode("ascii").splitlines():
        h, name = row.split("  ", 1)
        assert re.fullmatch("[0-9a-f]{64}", h) and name not in entries
        assert not PurePosixPath(name).is_absolute()
        assert ".." not in PurePosixPath(name).parts and ":" not in name
        assert "\\" not in name
        entries[name] = h
    return entries


def main(parent, scratch):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    originals = read_manifest((parent / "SHA256SUMS.txt").read_bytes())
    for name, h in originals.items():
        assert h == digest((parent / name).read_bytes()), name
    print(f"Verified all {len(originals)} entries of the journal distribution manifest.")
    for file in ["submission/verification.zip", "author-materials/development-sources.zip"]:
        with ZipFile(parent / file) as z:
            hs = read_manifest(z.read("SHA256SUMS.txt"))
            assert set(z.namelist()) == {"SHA256SUMS.txt", *hs}
            for name, h in hs.items():
                assert digest(z.read(name)) == h, name
                if file.startswith("submission/"):
                    assert digest((scratch / "verification" / name).read_bytes()) == h, name
            print(f"Verified all {len(hs)} manifest entries in {file}.")
    checks = parent / "author-materials" / "checks"
    release = read_manifest((checks / "main-release.sha256").read_bytes())
    for file, name in [
            (checks / "main-lean-validation.txt", "validation.txt"),
            (checks / "main-reconstruction.txt", "reconstruction.txt"),
            (checks / "main-expanded.sha256", "expanded.sha256"),
            (parent / "submission/quartic75-full.zip", "quartic75-full.zip")]:
        assert digest(file.read_bytes()) == release[name]
        print(release[name], file.name)
    log = (checks / "main-lean-validation.txt").read_text("utf8")
    claim = re.findall(r"^([0-9a-f]{64})  quartic75-full.zip$", log, re.M)
    assert claim == [release["quartic75-full.zip"]]
    expanded = read_manifest((checks / "main-expanded.sha256").read_bytes())
    anc = scratch / "verification/main/anc"
    mirror = scratch / "verification/companion/anc/Paper75/arxiv/anc"
    overlap = [p.name for p in mirror.iterdir() if p.is_file() and (anc / p.name).is_file()]
    for f in overlap:
        assert (anc / f).read_bytes() == (mirror / f).read_bytes(), f
    print(f"The {len(overlap)} shared numerical files in the two proof trees agree byte for byte.")
    with ZipFile(parent / "submission/quartic75-full.zip") as z:
        originals = {n for n in z.namelist() if n.endswith(".lean")}
        reference = {n.removeprefix("anc/") for n in expanded if n.endswith(".lean")}
        rebuilt = {p.relative_to(anc).as_posix() for p in anc.rglob("*.lean")}
        assert len(originals) == 1413 and rebuilt == originals == reference
        for n in sorted(originals):
            source = z.read(n)
            assert (anc / n).read_bytes() == source, n
            assert digest(source) == expanded["anc/" + n], n
        print("All 1,413 reconstructed Lean sources agree byte for byte with the standalone archive.")
        print("All 1,413 Lean digests agree with the expanded release manifest.")
        for n in ["coefficients.json", "lean/lakefile.toml", "lean/lake-manifest.json",
                  "lean/lean-toolchain", "lean/tools/field_data.py", "lean/tools/check_full.py"]:
            assert z.read(n) == (anc / n).read_bytes(), n
            assert digest(z.read(n)) == expanded["anc/"+n], n
        print("The field inputs, build pins and both Lean helper scripts agree.")
        entries = re.findall(r"^(BUILD|REUSE) ([0-9a-f]{64}) [0-9a-f]{64} (\w+)$", log, re.M)
        logs = {"lean/Quartic75/Full/" + mod + ".lean": h for _, h, mod in entries}
        full = {n for n in originals if n.startswith("lean/Quartic75/Full/")}
        assert len(entries) == 163 and logs.keys() == full
        for n in full:
            assert logs[n] == digest(z.read(n)), n
        c = Counter(kind for kind, _, _ in entries)
        print(f"All {len(entries)} individual Full source digests in the earlier Lean audit match.")
        print(f"The earlier audit labels {c['BUILD']} Full modules BUILD and {c['REUSE']} REUSE.")
        print("It also records 1,238 reused base modules and a rebuild of the umbrella.")
        axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^]]*)\]$", log, re.M)
        expected = {"Full75.seventy_five", "Full75.seventy_five_cycles",
                    "Full75.seventy_five_images", "Full75.seventy_five_disjoint",
                    "Quartic75.degrees", "Quartic75.field_projective"}
        assert len(axioms) == len(expected) and {n for n, _ in axioms} == expected
        for _, a in axioms:
            assert set(a.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}
        print("Six earlier axiom reports list propext, Classical.choice and Quot.sound.")
        print("This comparison checks source integrity and the earlier record. It does not run Lean.")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
