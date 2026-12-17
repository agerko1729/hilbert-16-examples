import Quartic75.Exterior.PEPanelRoots
import Quartic75.Exterior.PEBodyAxis

/-! # Pointwise error in the rationalized middle-panel values -/
namespace PeakEarly.Verify
open Quartic75 Set LateChord.ArcSize
noncomputable section
set_option autoImplicit false
variable {F z h j e b u w f g : ℝ}

private lemma quotient_error {S T H : ℝ} (hz : 1/10 ≤ z) (hz' : z ≤ 1)
    (ht : 1/100 ≤ T) (hs : |S-T| ≤ 3000*tol)
    (hf : |f| ≤ 10^6) (he : |delta*z^2*S*f-h*H| ≤ tol) :
    |f-h*(H/(z^2*delta*T))| ≤ 1/10^85 := by
  have ha : 1/100 ≤ z^2 := by nlinarith only [hz]
  have hb := mul_le_mul ha PKChord.delta_range.1.le (by norm_num) (sq_nonneg z)
  have hd : 1/1000 ≤ z^2*delta*T := by
    have := mul_le_mul hb ht (by norm_num) (mul_nonneg (sq_nonneg z) Dyadic.ChordForm.delta_pos.le)
    linarith only [this]
  have hp : 0 < z^2*delta*T := lt_of_lt_of_le (by norm_num) hd
  have hu : |z^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (by linarith only [hz]) hz'
  have hv : |delta| ≤ 12 := (abs_of_pos Dyadic.ChordForm.delta_pos).le.trans PKChord.delta_range.2.le
  have hh : |z^2*delta*T*f-h*H| ≤ 1/10^90 := by
    rw [show z^2*delta*T*f-h*H = (delta*z^2*S*f-h*H)-delta*z^2*(S-T)*f by ring]
    exact (minus he (prod (prod (prod hv hu) hs) hf)).trans (by norm_num [tol])
  rw [←mul_div_assoc,show f-h*H/(z^2*delta*T) =
    (z^2*delta*T*f-h*H)/(z^2*delta*T) by rw [sub_div,mul_div_cancel_left₀ _ hp.ne']]
  rw [div_eq_mul_inv]
  exact (prod hh (Body.inv_bound (by norm_num) hd)).trans (by norm_num)

theorem Patch.errors (hp : Patch z h j e b u w f g) (ht : Good F) (hz : z ∈ Icc (Z F) Ym)
    (hj : |j-kAt F z| ≤ tol) :
    |f-h*EU F z| ≤ 1/10^85 ∧ |g-h*EW F z| ≤ 1/10^85 := by
  have hl : 1/10 ≤ z := by linarith only [ht.small,ht.lower,hz.1]
  have hr : z ≤ 1 := by linarith only [hz.2,Ym_bounds.2]
  have hu := ht.patch_u hz
  have he := hu.trans (Body.u_le_e F z)
  have hb := Body.we_lower hl
  have hw := hb.trans (Body.w_le_a F z)
  obtain ⟨he',hb'⟩ := hp.roots.errors (by linarith only [hl]) (hz.2.trans Ym_bounds.2.le)
  have hj' := abs_le.mp hj
  have hU : |delta*u^2-(q*(1-z)-1-kAt F z)| ≤ 2*tol := by
    have hv := abs_le.mp hp.eu
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hj'.1,hj'.2]
  have hW : |delta*w^2-(1-p+p*z+kAt F z)| ≤ 2*tol := by
    have hv := abs_le.mp hp.ew
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hj'.1,hj'.2]
  have hu' : |u-uAbs F z| ≤ 1000*(2*tol) :=
    root_error hp.up (show 1/1000 ≤ uAbs F z by linarith only [hu]) hU
  have hw' : |w-wAbs F z| ≤ 1000*(2*tol) :=
    root_error hp.wp (show 1/1000 ≤ wAbs F z by linarith only [hw]) hW
  have hu'' : |(e+u)-(ue z+uAbs F z)| ≤ 3000*tol := by
    rw [show e+u-(ue z+uAbs F z) = (e-ue z)+(u-uAbs F z) by ring]
    exact (plus he' hu').trans (le_of_eq (by ring))
  have hw'' : |(b+w)-(we z+wAbs F z)| ≤ 3000*tol := by
    rw [show b+w-(we z+wAbs F z) = (b-we z)+(w-wAbs F z) by ring]
    exact (plus hb' hw').trans (le_of_eq (by ring))
  exact ⟨quotient_error hl hr (by linarith only [hu,he]) hu'' hp.fb hp.uf,
    quotient_error hl hr (by linarith only [hw,hb]) hw'' hp.gb hp.wg⟩

end
end PeakEarly.Verify
