import Quartic77.Upper.TouchNear
import Quartic77.Upper.TouchSmall

/-! In this band every tangent has a nonzero angular component and an almost constant height. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (dec dec_pos dec_le dec_add small)
open Cap77.Geom (plus minus prod)
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod
def speed (t h : ℝ) := N t h/V t h
variable (t : ℝ) {h : ℝ} (hh : h ∈ band) (hl : 0 < L t h)
include hh hl

theorem vb : L t h/2 ≤ L t h*(r t h-H true t h) := by
  linarith only [mul_le_mul_of_nonneg_left (rh t hh) hl.le]

theorem far (hu : dec 2400 ≤ L t h) : dec 2401 ≤ V t h := by
  have he := (dyB t hh true).trans (es 2401 80 (by decide))
  have hf : 10^1*dec 2401 ≤ dec 2400 := small (by decide)
  unfold V
  linarith only [vb t hh hl,(abs_le.mp he).1,hf,hu,dec_pos 2401]

theorem near (hu : L t h ≤ dec 2400) : eps/10^6 ≤ V t h := by
  have hy := mul_le_mul (ru t hh).range.1 (rise_size t hh hu) (by norm_num) (ru t hh).pos.le
  unfold V
  linarith only [vb t hh hl,hl,mul_le_mul_of_nonneg_left hy ep.le,ep]

theorem vp : 0 < V t h := by
  rcases le_total (dec 2400) (L t h) with ht|ht
  · exact (dec_pos _).trans_le (far t hh hl ht)
  · exact (div_pos ep (by positivity)).trans_le (near t hh hl ht)

theorem close_num (hu : L t h ≤ dec 2400) (hv : |h| ≤ dec 3999) :
    |N t h| ≤ eps*dec 1040 := by
  have ho := ((abs_of_pos hl).le.trans hu ⊗ᵦ hsize t hh false) ⊖ᵦ
    ((ru t hh).size ⊗ᵦ eabs ⊗ᵦ drift_size t hh hl hu hv)
  refine ho.trans ?_
  rw [show dec 2400*(eps*10^140)+2*eps*dec 1050=eps*(10^140*dec 2400+2*dec 1050) by ring]
  apply mul_le_mul_of_nonneg_left _ ep.le
  have ha : 10^140*dec 2400 ≤ dec 1041 := small (by decide)
  have hb : 2*dec 1050 ≤ dec 1041 := two_dec (by decide)
  have hc : 2*dec 1041 ≤ dec 1040 := two_dec (by decide)
  linarith only [ha,hb,hc]

theorem speed_size (hv : |h| ≤ dec 3999) : |speed t h| ≤ dec 1000 := by
  rw [speed,abs_div,abs_of_pos (vp t hh hl),div_le_iff₀ (vp t hh hl)]
  rcases le_total (dec 2400) (L t h) with ht|ht
  · refine (num_b t hh).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (far t hh hl ht) (dec_pos _).le))
    rw [←dec_add];exact dec_le (by decide)
  · refine (close_num t hh hl ht hv).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left (near t hh hl ht) (dec_pos _).le))
    have ha : 10^6*dec 1040 ≤ dec 1000 := small (by decide)
    linarith only [mul_le_mul_of_nonneg_left ha ep.le]

end
end Full77.Touch
