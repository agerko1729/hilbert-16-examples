import Quartic77.Full.FOPackedLit
import Quartic77.Full.FOTab3

/-! # Encoded proposal polynomials for arc 3 -/
namespace Full77.Tab3
open Packed
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
set_option Elab.async false

noncomputable def pL : Cache := cache_rows% L
theorem hL : pL = Cache.make L := by decide +kernel

noncomputable def pLd : Cache := cache_dx% L
theorem hLd : pLd = Cache.make (Level.dx L) := by decide +kernel

noncomputable def pA : Cache := cache_rows% A
theorem hA : pA = Cache.make A := by decide +kernel

noncomputable def pAd : Cache := cache_dx% A
theorem hAd : pAd = Cache.make (Level.dx A) := by decide +kernel

noncomputable def pFd : Cache := cache_dx% F
theorem hFd : pFd = Cache.make (Level.dx F) := by decide +kernel

end Full77.Tab3
