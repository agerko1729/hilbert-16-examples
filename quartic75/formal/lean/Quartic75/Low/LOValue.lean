import Quartic75.Low.LOLog
import Quartic75.Low.LOInputs
import Quartic75.Low.LOTest
import Quartic75.Low.LOWBounds
import Quartic75.Low.LOMassBand

/-! # Signs of the four low central tests -/
namespace LowChord
open Quartic75
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F : ℝ}

private theorem test_est (w : WallBounds) (hf : Window F) :
    -272454/10-13977347/1000*F+13+ref F-axisMass D false F ≤ test F ∧
    test F ≤ -272454/10-13977347/1000*F+21+ref F-axisMass D false F := by
  have hu := hf.u_bound
  have hw := w.cut hf
  have he := w.value hf
  rw [hf.good.value,diff_mass_D]
  constructor <;> linarith only [hu.1,hu.2.1,hw.1,hw.2,he.1,he.2]

private theorem log_est {l n u v m : ℤ} (P : LogOK l l n u v m)
    (he : Real.exp F = (l:ℝ)/n) : (u:ℝ)/m ≤ F ∧ F ≤ (v:ℝ)/m := by
  have h := P.bounds (x:=Real.exp F) ⟨he.ge,he.le⟩
  rwa [Real.log_exp] at h

private theorem test11 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 11/100) : 1 < test F := by
  have hW : axisMass D false F ≤ 3469 :=
    West.d11 (window_w hf) ht
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).1
  have hL := log_est (F:=F)
    (show LogOK 11 11 100 (-2207275) (-2207274) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.2,hR,hW,(test_est w hf).1]

private theorem test11413 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 11413/10^5) : test F < -1 := by
  have hW : 3116 ≤ axisMass D false F :=
    West.d11413 (window_w hf) ht
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).2
  have hL := log_est (F:=F)
    (show LogOK 11413 11413 (10^5) (-2170418) (-2170417) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.1,hR,hW,(test_est w hf).2]

private theorem test36 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 36/1000) : test F < -1 := by
  have hW : 20000 ≤ axisMass D false F :=
    West.d36 (window_w hf) ht
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).2
  have hL := log_est (F:=F)
    (show LogOK 36 36 1000 (-3324237) (-3324236) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.1,hR,hW,(test_est w hf).2]

private theorem test44 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 44/1000) : 1 < test F := by
  have hW : axisMass D false F ≤ 15900 :=
    West.d44 (window_w hf) ht
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).1
  have hL := log_est (F:=F)
    (show LogOK 44 44 1000 (-3123566) (-3123565) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.2,hR,hW,(test_est w hf).1]

private theorem test22 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 22/10000) : 1 < test F := by
  have hW : axisMass D false F ≤ 56201 :=
    (West.d_small (window_w hf) (F:=F) (by rw [ht]; norm_num)).2
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).1
  have hL := log_est (F:=F)
    (show LogOK 22 22 10000 (-6119298) (-6119297) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.2,hR,hW,(test_est w hf).1]

private theorem test29 (w : WallBounds) (g : SmallRef)
    (hf : Window F) (ht : Real.exp F = 29/10000) : test F < -1 := by
  have hW : 55899 ≤ axisMass D false F :=
    (West.d_small (window_w hf) (F:=F) (by rw [ht]; norm_num)).1
  have hR := (abs_le.mp (g (F:=F) (by rw [ht]; norm_num))).2
  have hL := log_est (F:=F)
    (show LogOK 29 29 10000 (-5843045) (-5843044) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.1,hR,hW,(test_est w hf).2]

private theorem test1544 (w : WallBounds) (g : RefBounds)
    (hf : Window F) (ht : Real.exp F = 1544/10^25) : test F < -1 := by
  have hW : 55899 ≤ axisMass D false F :=
    (West.d_small (window_w hf) (F:=F) (by rw [ht]; norm_num)).1
  have hR := g.lower ht.le
  have hL := log_est (F:=F)
    (show LogOK 1544 1544 (10^25) (-50222496) (-50222495) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.1,hR,hW,(test_est w hf).2]

private theorem test1546 (w : WallBounds) (g : RefBounds)
    (hf : Window F) (ht : Real.exp F = 1546/10^25) : 1 < test F := by
  have hW : axisMass D false F ≤ 56201 :=
    (West.d_small (window_w hf) (F:=F) (by rw [ht]; norm_num)).2
  have hR := g.upper ht.ge
  have hL := log_est (F:=F)
    (show LogOK 1546 1546 (10^25) (-50221202) (-50221201) 1000000 by decide +kernel)
    (by rw [ht]; norm_num)
  push_cast at hL
  linarith only [hL.2,hR,hW,(test_est w hf).1]

def Signs (j : Fin 4) : Prop :=
  direction j*test (Real.log (stop j)) < -1 ∧ 1 < direction j*test (Real.log (start j))

theorem signs0 (w : WallBounds) (g : SmallRef) : Signs 0 := by
  have ha := test11 w g (start_window 0) (Real.exp_log (start_pos 0))
  have hb := test11413 w g (stop_window 0) (Real.exp_log (stop_pos 0))
  change 1*test (Real.log (stop 0)) < -1 ∧ 1 < 1*test (Real.log (start 0))
  constructor <;> linarith only [ha,hb]

theorem signs1 (w : WallBounds) (g : SmallRef) : Signs 1 := by
  have ha := test36 w g (start_window 1) (Real.exp_log (start_pos 1))
  have hb := test44 w g (stop_window 1) (Real.exp_log (stop_pos 1))
  change (-1)*test (Real.log (stop 1)) < -1 ∧ 1 < (-1)*test (Real.log (start 1))
  constructor <;> linarith only [ha,hb]

theorem signs2 (w : WallBounds) (g : SmallRef) : Signs 2 := by
  have ha := test22 w g (start_window 2) (Real.exp_log (start_pos 2))
  have hb := test29 w g (stop_window 2) (Real.exp_log (stop_pos 2))
  change 1*test (Real.log (stop 2)) < -1 ∧ 1 < 1*test (Real.log (start 2))
  constructor <;> linarith only [ha,hb]

theorem signs3 (w : WallBounds) (g : RefBounds) : Signs 3 := by
  have ha := test1544 w g (start_window 3) (Real.exp_log (start_pos 3))
  have hb := test1546 w g (stop_window 3) (Real.exp_log (stop_pos 3))
  change (-1)*test (Real.log (stop 3)) < -1 ∧ 1 < (-1)*test (Real.log (start 3))
  constructor <;> linarith only [ha,hb]

#print axioms signs0
#print axioms signs3
end
end LowChord

