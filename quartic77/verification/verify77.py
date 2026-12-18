"""Run in a Python environment with python-flint installed."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import flint,cert20,macro20,clip,finite,stableclip,catalogue
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    print("Python",sys.version.split()[0],"python-flint",flint.__version__,flush=True)
    cert20.certify()
    macro20.check()
    clip.check()
    stableclip.check()
    finite.check()
    catalogue.check()
    print("All interval and rational checks for 77 hyperbolic cycles and the multiplicity construction passed.")
    print("For the coefficient formula and analytic estimates, see quartic77.pdf.")
