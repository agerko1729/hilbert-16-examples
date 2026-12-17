import Quartic77.Upper.Chord.UTail

/-! # A one-sided bound for the arctangent primitive on the last interval -/
namespace Low77.Last
open Set Mid.Prim
open LowChord.Mid.Prim (poly appr)
variable {t : ℝ}

def mark (v : ℚ) : ℚ :=
  let x := (2677950/100000*v-2)/(1+2*(2677950/100000*v))
  let a := 1107152/10^6+(x-x^3/3+x^5/5-x^7/7+x^9/9-x^11/11)
  3752229*v/(1+(2677949/100000*v)^2) + 174073*a + 2755*v

noncomputable section
set_option maxHeartbeats 900000

theorem atan_est (h : 3/2 ≤ t) (g : t ≤ 3) :
    Real.arctan t ≤ 1107152/10^6 + poly ((t-2)/(1+2*t)) := by
  have hb : Real.arctan 2 ≤ 1107151/10^6 := by
    have h := (abs_le.mp (LowChord.Mid.Prim.approx (x:=2) (by norm_num) (Or.inl le_rfl))).2
    norm_num [appr,poly] at h
    linarith only [h]
  have ht := Real.arctan_add (show t*(-2:ℝ) < 1 by linarith only [h])
  rw [Real.arctan_neg,show t+ -2=t-2 by ring,show 1-t* -2=1+2*t by ring] at ht
  have hp : 0 < 1+2*t := by linarith only [h]
  have hs : |(t-2)/(1+2*t)| ≤ 1/3 := abs_le.mpr
    ⟨(le_div_iff₀ hp).mpr (by linarith only [h]),(div_le_iff₀ hp).mpr (by linarith only [g])⟩
  linarith only [ht,hb,(abs_le.mp (LowChord.Mid.Prim.small hs)).2]

theorem mark_fit (v : ℚ) (hl : (6:ℝ)/100 ≤ v) (hu : (v:ℝ) ≤ 1/10) : V v ≤ (mark v:ℝ) := by
  have hp : (0:ℝ) < v := by linarith only [hl]
  have ha := mul_le_mul_of_nonneg_right scale_range.1 hp.le
  have hb := mul_le_mul_of_nonneg_right scale_range.2 hp.le
  have hx : 0 < lo := by norm_num [lo]
  have hd := pow_le_pow_left₀ (mul_nonneg hx.le hp.le) ha 2
  have hs := add_le_add_right hd 1
  have h₁ := div_le_div₀ (show (0:ℝ) ≤ 3752229*v by positivity)
    (mul_le_mul_of_nonneg_right Mid.Prim.a_range.2 hp.le) (by positivity) hs
  have ht : (3:ℝ)/2 ≤ hi*v ∧ hi*v ≤ 3 := by unfold hi;constructor <;>linarith only [hl,hu]
  have hy := (Real.arctan_strictMono.monotone hb).trans (atan_est ht.1 ht.2)
  have ho : 0 ≤ Real.arctan (scale*v) :=
    by simpa using Real.arctan_strictMono.monotone (mul_nonneg scale_pos.le hp.le)
  have h₂ := mul_le_mul Mid.Prim.b_range.2 hy ho (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right Mid.Prim.c_range.2 hp.le
  unfold V den
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
  unfold mark lo hi poly
  push_cast
  rfl

theorem mark_left : 270000 ≤ V (308/1000) := by
  have h := (bound (x:=308/1000) ⟨le_rfl,le_rfl⟩ (by norm_num [lo])
    (Or.inr (by norm_num [lo]))).1
  norm_num [vL,lo,hi,tangentApprox,appr,poly] at h
  linarith only [h]

end
end Low77.Last
