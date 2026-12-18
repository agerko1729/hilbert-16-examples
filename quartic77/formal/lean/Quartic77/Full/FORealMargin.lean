import Quartic77.Full.FORealPole
import Quartic77.Full.FOProjective

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
variable {T : Tree} {P : Box} {k : Label} {j w : ℝ}

/-- Keep the better of the two wall distances when multiplying the margins. -/
lemma wall_margin (t : ℝ) {h : ℝ} (hh : h∈strip) :
    1/10^52 ≤ coeff.D t (rat.lam t h) := by
  rw [D_true]
  have hd : (1:ℝ)/10 ≤ d := by linarith only [d_bounds.1]
  have hc := rat_clear t hh
  have hm : 1/10^52 ≤ h*d :=
    (show (1:ℝ)/10^52 ≤ 1/10^51*(1/10) by norm_num).trans (mul_le_mul hh.1.le hd (by norm_num) (h_pos hh).le)
  apply hm.trans
  rcases le_total (rat.y t h) 0 with hz | hz
  · have h' := mul_le_mul hc.1 (show d≤d-rat.y t h by linarith only [hz])
      (by linarith only [hd]) ((h_pos hh).le.trans hc.1)
    linarith only [h']
  · have h' := mul_le_mul hc.2 (show d≤d+rat.y t h by linarith only [hz])
      (by linarith only [hd]) ((h_pos hh).le.trans hc.2)
    linarith only [h']

def scoreDen (P : Box) (k : Label) (j w : ℝ) :=
  let t := P.t j
  let v := trueLam P j w
  coeff.Q t v*Coeff.sq (coeff.K t v)*coeff.D t v*k.left t w*k.right t w

lemma Valid.den (h : Valid T k) (hr : Rooted T) (hp : T.Has P) (hj : j∈span) (hw : w∈dom) :
    Den (10^97) (10^29) (scoreDen P k j) w := by
  have r := h.reach hr hp hj hw le_rfl (by norm_num)
  have hr' := h.lw hr hp hj hw
  have he : trueLam P j w = rat.lam (P.t j) (H w) := rfl
  have hb := H_band (dom_wide hw)
  have hd : Den (10^52) (10^28) (fun z => coeff.D (P.t j) (trueLam P j z)) w :=
    Den.of_bounds (by positivity) (by positivity) r.dm.right (wall_margin _ (H_strip hw))
      ((r.dr hr').trans (by norm_num))
  have hq := r.qDen hr' hb he
  have hk := r.kDen hr' hb he
  have hl := (h.label.left hw r.x).1
  have hu := (h.label.right hw r.x).1
  exact ((((hq.mul (hk.mul hk)).mul hd).mul hl).mul hu).mono (by norm_num) (by norm_num)

end CertReal

end
end Full77
