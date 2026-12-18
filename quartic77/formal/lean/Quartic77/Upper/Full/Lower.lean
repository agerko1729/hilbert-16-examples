import Quartic77.Upper.Full.Bound
import Quartic77.Upper.Full.Short

namespace Full77.Upper
open Rescale Quartic77.Tangency Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

theorem curve_value : CertReal.value Tab.tree Tab.label.real = curve := by
  funext w
  have hv : Tab.label.real.V w = Ends.eval vCoeffs w := by
    change Level.val Tab.label.V 0 w = _
    rw [Ends.eval_zero,Tab.oddCoeffs]
  simp only [CertReal.value,curve,bits,Int.cast_pow,Int.cast_ofNat,Tab.score,hv,Ends.eval_dyadic]

theorem normalized_tangent {x : ℝ} (hp : 0 < x) (hb : 1/10^5000 ≤ x^2) (hw : x^2 ∈ CertReal.wide) :
    |normalized period x - ordinary weight x| ≤ 1/10^10 + 1/10^6*x^20 := by
  have hs := near_tangent hw hb
  rw [curve_value,abs_sub_comm] at hs
  have ht := scaled_gap hs (by norm_num : |(1:ℝ)| ≤ 2)
  simp only [mul_one] at ht
  change |normalized period x - pull curve x| ≤ _ at ht
  rw [(curve_eq hp).self_of_nhds,model_eq] at ht
  have hh : |x| ≤ 1 := by rw [abs_of_pos hp]; nlinarith only [hw.2]
  have h1 := abs_le.mp (value_ok.error hh)
  have h2 := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,pow_nonneg hp.le 20]

theorem nominal_inside {h : ℝ} (hl : 1/10^5000 ≤ h) (hu : h ≤ label (1/25)) :
    1/10^330 < period h := by
  have hg : 0 < h := lt_of_lt_of_le (by positivity) hl
  let x := Real.sqrt (10^32*h)
  have hx : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have he : x^2=10^32*h := Real.sq_sqrt (by positivity)
  have hd : h=label x := by rw [label,H_eq,he]; ring
  have hb : 1/10^5000 ≤ x^2 := hl.trans (by rw [he];exact le_mul_of_one_le_left hg.le (by norm_num))
  have hr : x ≤ 1/25 := by
    rw [hd,label,label,H_eq,H_eq] at hu
    nlinarith only [hu]
  have hw : x^2 ∈ CertReal.wide := ⟨sq_nonneg _,by nlinarith only [hx,hr]⟩
  rw [hd]
  have hp := below_first ⟨hx.le,hr⟩
  have ht := (abs_le.mp (normalized_tangent hx hb hw)).1
  have hv : 1/10^10 < normalized period x := by linarith only [hp,ht,pow_nonneg hx.le 20]
  unfold normalized at hv
  rw [lt_div_iff₀ size_pos,size,one_div_mul_one_div,←pow_add] at hv
  exact hv

theorem nominal_at {h : ℝ} (hl : 1/10^5000 ≤ h) (hu : h ≤ 1/10^39) :
    1/10^330 < Scalar.nominal F h := by
  have hp : 0 < h := lt_of_lt_of_le (by positivity) hl
  rw [nominal_eq ⟨hp,by constructor <;> linarith only [hp,hu]⟩]
  exact nominal_inside hl (hu.trans (by rw [label,H_eq];norm_num))

#print axioms nominal_at
end
end Full77.Upper
