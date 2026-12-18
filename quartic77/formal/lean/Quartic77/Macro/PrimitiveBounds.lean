import Quartic77.Macro.Primitive
import Quartic77.Exterior.WallBoxes
import Quartic75.Low.LOArctan

/-! # Numerical bounds for the elementary primitive along W -/

namespace Low77.Mid.Prim
open Quartic77.Fixed Low77.Bounds
noncomputable section
set_option maxRecDepth 8192

private def pmI := subI pI (numI 1)
private def scaleI := intI 26779492 26779494 (10^6)
private def aBox := divI (((subI mI (numI 1)).mul a0I).mul pI) ((numI 2).mul (sqI pmI))
private def bBox := divI (aBox.add (divI (mI.mul a1I) pmI)) scaleI
private def cBox := divI ((mI.add (divI (numI 3) (numI 2))).mul a2I) pI

private theorem pmF : Fit pmI ((Data.p:ℝ)-1) := pF.sub oneF
private theorem scaleF : Fit scaleI scale :=
  ((qF.sub pF).div pmF (by decide +kernel)).sqrt _ (by decide +kernel)
private theorem coefA : Fit aBox a :=
  (((mF.sub oneF).mul a0F).mul pF).div (twoF.mul pmF.sq) (by decide +kernel)
private theorem coefB : Fit bBox b :=
  (coefA.add ((mF.mul a1F).div pmF (by decide +kernel))).div scaleF (by decide +kernel)
private theorem coefC : Fit cBox c :=
  ((mF.add (threeF.div twoF (by decide +kernel))).mul a2F).div pF (by decide +kernel)

def lo : ℝ := 2677949/100000
def hi : ℝ := 2677950/100000

theorem scale_range : lo ≤ scale ∧ scale ≤ hi := by
  have h := scaleF.range 2677949 2677950 100000 (by decide +kernel)
  simpa only [Int.cast_ofNat,lo,hi] using h

theorem a_range : 3752227 ≤ a ∧ a ≤ 3752229 := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using
    coefA.range 3752227 3752229 1 (by decide +kernel)

theorem b_range : 174071 ≤ b ∧ b ≤ 174073 := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using
    coefB.range 174071 174073 1 (by decide +kernel)

theorem c_range : 2754 ≤ c ∧ c ≤ 2755 := by
  simpa only [Int.cast_ofNat,Int.cast_one,div_one] using
    coefC.range 2754 2755 1 (by decide +kernel)

open LowChord.Mid.Prim (appr poly)

/-- Extend the argument range at the lower end by shifting by one half. -/
def tangentApprox (x : ℝ) :=
  if x < 1/2 then appr (1/2) + poly ((x-1/2)/(1+x/2)) else appr x

theorem tangent_error {x : ℝ} (hl : 1/5 ≤ x) (hu : x ≤ 2 ∨ 3 ≤ x) :
    |Real.arctan x - tangentApprox x| ≤ 2/10^6 := by
  by_cases h : x < 1/2
  · rw [tangentApprox,if_pos h]
    have he := Real.arctan_add (show x*(-(1/2:ℝ)) < 1 by linarith)
    rw [Real.arctan_neg,show x + -(1/2:ℝ) = x-1/2 by ring,
      show 1-x*(-(1/2:ℝ)) = 1+x/2 by ring] at he
    have hp : 0 < 1+x/2 := by linarith
    have ha : |(x-1/2)/(1+x/2)| ≤ 1/3 := abs_le.mpr
      ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩
    have hb := abs_le.mp (LowChord.Mid.Prim.small ha)
    have hc := abs_le.mp (LowChord.Mid.Prim.approx (x:=1/2) le_rfl (Or.inl (by norm_num)))
    rw [abs_le]
    constructor <;> linarith only [he,hb.1,hb.2,hc.1,hc.2]
  · rw [tangentApprox,if_neg h]
    exact (LowChord.Mid.Prim.approx (le_of_not_gt h) hu).trans (by norm_num)

def vL (l r : ℝ) := 3752227*l/(1+(hi*r)^2) + 174071*(tangentApprox (lo*l)-2/10^6) + 2754*l
def vU (l r : ℝ) := 3752229*r/(1+(lo*l)^2) + 174073*(tangentApprox (hi*r)+2/10^6) + 2755*r

theorem bound {l r x : ℝ} (h : l ≤ x ∧ x ≤ r)
    (hp : 1/5 ≤ lo*l) (hr : hi*r ≤ 2 ∨ 3 ≤ lo*l) :
    vL l r ≤ V x ∧ V x ≤ vU l r := by
  have hl : 0 < lo := by norm_num [lo]
  have hh : 0 < hi := by norm_num [hi]
  have lpos : 0 < l := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hp) hl.le
  have xpos := lpos.trans_le h.1
  have rpos := xpos.trans_le h.2
  have ha := mul_le_mul scale_range.1 h.1 lpos.le scale_pos.le
  have hb := mul_le_mul scale_range.2 h.2 xpos.le hh.le
  have hab := ha.trans hb
  have h₁ := (abs_le.mp (tangent_error hp (hr.imp_left (fun hz => hab.trans hz)))).1
  have h₂ := (abs_le.mp (tangent_error (hp.trans hab) (hr.imp_right (fun hz => hz.trans hab)))).2
  have h₃ := Real.arctan_strictMono.monotone ha
  have h₄ := Real.arctan_strictMono.monotone hb
  have h₅ : 0 ≤ Real.arctan (scale*x) := by
    simpa using Real.arctan_strictMono.monotone (mul_nonneg scale_pos.le xpos.le)
  have ad : 0 ≤ a := by linarith only [a_range.1]
  have cd : 0 ≤ c := by linarith only [c_range.1]
  have dd : 1+(lo*l)^2 ≤ den x := add_le_add_right (pow_le_pow_left₀ (by positivity) ha 2) _
  have dd' : den x ≤ 1+(hi*r)^2 :=
    add_le_add_right (pow_le_pow_left₀ (mul_nonneg scale_pos.le xpos.le) hb 2) _
  have ll := div_le_div₀ (mul_nonneg ad xpos.le)
    (mul_le_mul a_range.1 h.1 lpos.le ad) (den_pos x) dd'
  have rr := div_le_div₀ (show 0 ≤ 3752229*r by positivity)
    (mul_le_mul a_range.2 h.2 xpos.le (by norm_num)) (by positivity) dd
  unfold V vL vU
  constructor
  · linarith only [ll,h₁,h₃,mul_le_mul_of_nonneg_right b_range.1 h₅,
      mul_le_mul c_range.1 h.1 lpos.le cd]
  · linarith only [rr,h₂,h₄,mul_le_mul_of_nonneg_right b_range.2 h₅,
      mul_le_mul c_range.2 h.2 xpos.le (by norm_num)]

end
end Low77.Mid.Prim
