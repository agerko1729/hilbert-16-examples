"""Verify and package the extension for full central ovals.

In Full75 source ./local.ps1 and run

  python -I -B build_full.py --warm --target 'FOVer*' --jobs 2 --panels 2
  python -I -B build_full.py --warm --target FOSeventyFive
  python -I -B build_full.py

The last command builds the source-only quartic75-full.zip and
validation.txt in output/ after checking the bound, axioms, rational
inputs and preservation of the preceding distribution. For the
verification environment and cache assumptions see build_center.py
in Center75. Earlier module groups from Exterior75 are loaded from
the pinned Peak75 distribution. A --warm check before that release
may use the latest pinned Exterior or Annular release. Cache entries
then track source and object hashes of all transitive Exterior imports.
"""
import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXTERIOR = HERE.parent / "Exterior75"
EXAMPLES = """
example : Quartic75.polyX.totalDegree = 4 ∧ Quartic75.polyZ.totalDegree = 4 :=
  Quartic75.degrees

example : ∃ v : Fin 75 → Set (ℝ × ℝ), Function.Injective v ∧
    (∀ i, v i ∈ Quartic75.Dynamics.hyperbolicCycles Quartic75.field) ∧
    ∀ i j, i ≠ j → Disjoint (v i) (v j) :=
  Full75.seventy_five_disjoint
"""


def configuration():
    spec = importlib.util.spec_from_file_location("build_exterior", EXTERIOR / "build_exterior.py")
    preceding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(preceding)
    driver, previous = preceding.configuration()
    stage = max(preceding.PINS, default=0) if "--warm" in sys.argv else 59
    if stage not in preceding.PINS:
        if set(sys.argv).intersection(["--help", "-h", "--core-only"]):
            return driver, previous
        raise ValueError("Pin the 59-cycle Peak release before building the Full extension")
    return driver, previous + (preceding.pinned(driver, stage),)


def main():
    driver, previous = configuration()
    driver.main(layer="Full", folder=HERE, prefixes=("FO",), previous=previous,
                root="FOSeventyFive", theorem="Full75.seventy_five", count=75,
                more_lemmas=("Full75.seventy_five_disjoint", "Full75.seventy_five_cycles",
                             "Quartic75.degrees", "Quartic75.field_projective"),
                more_tools=(HERE / "check_full.py",), audit_examples=EXAMPLES,
                description=__doc__, more_guides=(HERE / "GAUGE.txt",))


if __name__ == "__main__":
    main()
