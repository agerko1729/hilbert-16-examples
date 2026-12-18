import Quartic77.Exterior.PeakNominal
import Quartic77.Exterior.WallBoxes

/-!
# The crest and the quadratic weight of a whole exterior oval

Here B is the absolute height on the axis, divided by q, and C is
the abscissa of its unique maximum between 0 and A.
-/
namespace Peak77.Whole
open Quartic77.Fixed Quartic77.Fixed.Dyadic.ChordForm Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {x y z : ℝ}

def A := 1-1/q
def C := 2789*A/2790
def B (z : ℝ) := z^2789*(A-z)
def slope (z : ℝ) := z^2788*(C-z)
abbrev E := H₂
abbrev a₂ := (Chart.m+3/2)*(Data.a5:ℝ)

open Low77.Bounds
private def AI := subI (numI 1) (divI (numI 1) qI)
private def CI := divI (mI.mul AI) (mI.add (numI 1))
private def azI := (mI.add (divI (numI 3) (numI 2))).mul a5I
private def polyI (v : _root_.Dyadic.Box) :=
  (((subI mI (numI 1)).mul a3I).add ((mI.mul a4I).mul v)).add (azI.mul (sqI v))

private theorem AF : Fit AI A := oneF.sub (oneF.div qF (by decide +kernel))
private theorem CF : Fit CI C := by
  have ht := (mF.mul AF).div (mF.add oneF) (by decide +kernel)
  rwa [Chart.m_eq,show (2789:ℝ)+1=2790 by norm_num] at ht
private theorem azF : Fit azI a₂ := (mF.add (threeF.div twoF (by decide +kernel))).mul a5F
private theorem polyF {v : _root_.Dyadic.Box} (hz : Fit v z) : Fit (polyI v) (E z) :=
  (((mF.sub oneF).mul a3F).add ((mF.mul a4F).mul hz)).add (azF.mul hz.sq)

theorem bounds : 9/10 < C ∧ C+1/10000 < A ∧ A < 1 := by
  have h := AF.range 90468 90469 100000 (by decide +kernel)
  push_cast at h
  unfold C
  refine ⟨?_,?_,?_⟩ <;> linarith only [h.1,h.2]

theorem Cpos : 0 < C := lt_trans (by norm_num) bounds.1
theorem CA : C < A := by linarith only [bounds.2.1]
theorem Apos : 0 < A := Cpos.trans CA

theorem i0 : 0 < E 0 := by
  have h : Fit (numI 0) (0:ℝ) := by simpa only [Int.cast_zero] using numF 0
  have k := (polyF h).range 31 32 1 (by decide +kernel)
  push_cast at k
  linarith only [k.1]

theorem iA : E A < 0 := by
  have h := (polyF AF).range (-10) (-1) 100000 (by decide +kernel)
  push_cast at h
  linarith only [h.2]

theorem iNear (hx : C-1/10^9 ≤ x) (hy : x ≤ C) : E x ≤ -(1/10^5) := by
  have h : Fit (intI (-1) 0 (10^9)) (x-C) :=
    intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hx,hy])
  have hh := h.add CF
  rw [sub_add_cancel] at hh
  have ht := (polyF hh).range (-10) (-1) 100000 (by decide +kernel)
  push_cast at ht
  linarith only [ht.2]

theorem iC : E C < 0 := lt_of_le_of_lt (iNear (by linarith) le_rfl) (by norm_num)
theorem a₂pos : 0 < a₂ := by
  have h := azF.range 38 39 1 (by decide +kernel)
  push_cast at h
  linarith only [h.1]

theorem iRight (hx : C ≤ x) (hy : x ≤ A) : E x < 0 := by
  have h : (A-C)*E x = (A-x)*E C + (x-C)*E A - (A-C)*a₂*(x-C)*(A-x) := by
    unfold E H₂ Quartic77.Fixed.Dyadic.ChordForm.H a₂
    ring
  rcases hx.eq_or_lt with rfl|hx
  · exact iC
  have ht : 0 ≤ (A-C)*a₂*(x-C)*(A-x) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr CA.le) a₂pos.le)
      (sub_nonneg.mpr hx.le)) (sub_nonneg.mpr hy)
  by_contra! he
  linarith only [h,ht,mul_nonneg (sub_nonneg.mpr CA.le) he,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) iC.le,
    mul_neg_of_pos_of_neg (sub_pos.mpr hx) iA]

theorem E_cont : Continuous E := by unfold E H₂ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
theorem B_cont : Continuous B := by unfold B; fun_prop
theorem slope_cont : Continuous slope := by unfold slope; fun_prop

theorem B_der (x : ℝ) : HasDerivAt B (2790*slope x) x := by
  apply (((hasDerivAt_id' x).pow 2789).mul ((hasDerivAt_const x A).sub (hasDerivAt_id' x))).congr_deriv
  change (2789:ℝ)*x^2788*1*(A-x) + x^2789*(0-1) = _
  rw [show x^2789=x^2788*x from pow_succ _ _]
  unfold slope C
  ring

theorem B_inc : StrictMonoOn B (Icc 0 C) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) B_cont.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(B_der x).deriv,slope]
  exact mul_pos (by norm_num) (mul_pos (pow_pos hx.1 _) (sub_pos.mpr hx.2))

theorem B_dec : StrictAntiOn B (Icc C A) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) B_cont.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(B_der x).deriv,slope]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (pow_pos (Cpos.trans hx.1) _) (sub_neg.mpr hx.1))

theorem B_max (hx : x ∈ Icc 0 A) : B x ≤ B C := by
  rcases le_total x C with h|h
  · exact B_inc.monotoneOn ⟨hx.1,h⟩ ⟨Cpos.le,le_rfl⟩ h
  · exact B_dec.antitoneOn ⟨le_rfl,CA.le⟩ ⟨h,hx.2⟩ h

theorem B_pair (hx : 0 ≤ x) (hy : y ≤ A) (h : x < y) (he : B x = B y) :
    x < C ∧ C < y := by
  constructor
  · by_contra! hh
    exact (B_dec ⟨hh,h.le.trans hy⟩ ⟨hh.trans h.le,hy⟩ h).ne' he
  · by_contra! hh
    exact (B_inc ⟨hx,h.le.trans hh⟩ ⟨hx.trans h.le,hh⟩ h).ne he

end
end Peak77.Whole
