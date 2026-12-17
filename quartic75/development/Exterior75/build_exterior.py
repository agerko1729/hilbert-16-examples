"""Verify and package the exterior peak and annulus extensions.

Source ./local.ps1 in Exterior75 and run

  python -I -B build_exterior.py --warm --target 'PKBatch*' --jobs 2 --panels 2
  python -I -B build_exterior.py --warm --target PKFiftyOne
  python -I -B build_exterior.py
  python -I -B build_exterior.py --stage 57 --warm --target ARFiftySeven
  python -I -B build_exterior.py --stage 57
  python -I -B build_exterior.py --stage 59

The --stage option takes 51 (default), 57 or 59. Stages share the
Quartic75.Exterior namespace and verification cache. Release checks
cover the count, field inputs, theorem axioms and exact preservation
of proofs from the preceding stage. The archives and reports go in
Exterior75/output, Annular75/output and Peak75/output respectively.
Only sources and explanatory files enter the ZIP.
See Center75/build_center.py for the trust assumptions, cache details
and options for selecting a different count, guide and archive.
"""

import argparse
import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LOW = HERE.parent / "Low75"
LOW_ZIP = "4f8e0f5b7dffe1f559e35425e5c42fff722b637142da4e77621e920ef5d8efb7"
LOW_LOG = "64a332fdb474ed40e4fb0c7574485e1d909cdf140e87fa0eb2e9238ba99eb1e9"
LOW_COUNT = 102
STAGES = {
    51: ("Exterior", "EXTERIOR.txt", "PKFiftyOne", "PKChord.fifty_one", ("EP", "PK")),
    57: ("Annular", "ANNULUS.txt", "ARFiftySeven", "RingChord.fifty_seven", ("EA", "AR")),
    59: ("Peak", "PEAK.txt", "PEFiftyNine", "PeakEarly.fifty_nine", ("PE",)),
}
PINS = {
    51: (228, "72b79fda5f2c5b3cbbd7bc4513fb619c2edc1f32996c23a4417ffdb5f6941234",
         "5833aed67a4d516684d8dad78bbdedd6e63442a4cd0e2148668d0ecc98feb02c"),
    57: (338, "fd2cf3049dd2f90c9fa408dbe7917d5687e55e27a3a1483dec999dd3bc0e9077",
         "7d09a0612ebca4b0a39fcdc88583dd462ca0d06b14cf65c3e6a1f8cbfd7a9370"),
    59: (535, "24abc8e00ec3b6e8900ab4378af56bb2239cf9e1bfe77d5b6d780938f2e2deba",
         "89fb4bdc5b8e246f6c0df53253279c5e313b5cdd0b197e465d599d731134beec"),
}


def configuration():
    spec = importlib.util.spec_from_file_location("build_low", LOW / "build_low.py")
    preceding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(preceding)
    driver, previous = preceding.configuration()
    low = driver.Release("Low", LOW, ("LO", "RC"), "LOFortyFour", LOW_COUNT, LOW_ZIP, LOW_LOG)
    return driver, previous + (low,)


def prefixes(stage):
    return tuple(p for n in STAGES if n <= stage for p in STAGES[n][4])


def pinned(driver, stage):
    roots = tuple(STAGES[n][2] for n in STAGES if n <= stage)
    return driver.Release("Exterior", HERE, prefixes(stage), roots,
                          *PINS[stage], title=STAGES[stage][0])


def main():
    driver, previous = configuration()
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--stage", type=int, choices=STAGES, default=51)
    profile, argv = parser.parse_known_args()
    sys.argv[1:] = argv
    stage = profile.stage
    title, guide, root, theorem, _ = STAGES[stage]
    preceding = None
    if stage != min(STAGES):
        prior = max(n for n in STAGES if n < stage)
        if prior in PINS:
            preceding = pinned(driver, prior)
        elif not set(argv).intersection(["--warm", "--help", "-h"]):
            raise ValueError(f"Pin the preceding {prior}-cycle release before publishing")
    driver.main(layer="Exterior", folder=HERE, prefixes=prefixes(stage), previous=previous,
                root=root, theorem=theorem, count=stage, description=__doc__, title=title,
                guide=guide, preceding=preceding)


if __name__ == "__main__":
    main()
