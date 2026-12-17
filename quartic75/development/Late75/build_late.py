"""Check and package the Late extension of the rational quartic project.

From Late75, run . ./local.ps1 and then use

  python -I -B build_late.py --warm --target 'LLBatch*' --jobs 2 --panels 2

Replace the quoted module pattern as needed. Explicit targets and their
dependencies require only source files. A warm run produces no release.
It compiles Lean objects in an extracted staging tree and caches each
successful object by its source and dependencies. This example checks
two batch modules concurrently. Raise both limits to four if available
memory permits. Use --jobs 1 for a serial run.

To check the lower bound and axiom lists and produce the source-only
ZIP, run python -I -B build_late.py. Specify --fresh to recompile all
Late modules. See Center75/build_center.py for the trust assumptions.
"""

import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
CENTER = HERE.parent / "Center75"
CENTER_ZIP = "160f9c379f51c87b0d1761a3f92c7a8503734ce24eee8f49bc8590d6d210723f"
CENTER_LOG = "ba96d4e47c390d843f077e171ad9eeddd578a16b440ab952e98aa028e0140bdd"


def configuration():
    spec = importlib.util.spec_from_file_location("build_center", CENTER / "build_center.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    center = driver.Release("Center", CENTER, ("CC", "WC"), "WCTwentyFour", 94,
                            CENTER_ZIP, CENTER_LOG)
    return driver, driver.PREVIOUS + (center,)


def main():
    driver, previous = configuration()
    driver.main(layer="Late", folder=HERE, prefixes=("LL",), previous=previous,
                root="LLThirtyFour", theorem="LateChord.thirty_four", count=34, description=__doc__)


if __name__ == "__main__":
    main()
