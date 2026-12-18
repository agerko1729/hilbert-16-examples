import Quartic77.Upper.Exterior.UpperWall
import Quartic77.Upper.Exterior.WallZones

/-! # Excluding an upper cut above the low transition -/
namespace Lower77.Wall.Plus
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Low77.Fractions (sr)
open ChordForm (delta_pos)
open Peak77.Nominal (Positive minor)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {s F l r : ℝ}

theorem sig (hs : s ∈ band) (v : Valid true F s) (b : Bounds s) : signal true sr F s ≤ -1 := by
  let A := H₂ (Q s)/(U true s+uAbs F (Q s))
  let B := H₁ (Q s)/(W true s+wAbs F (Q s))
  have hu : A ≤ 100 := (div_le_iff₀ v.uplus).mpr (by
    have hp : 0 ≤ uAbs F (Q s) := Real.sqrt_nonneg _
    linarith only [b.u,b.hu,hp])
  have hw : B ≤ 34900 := (div_le_iff₀ v.wplus).mpr (by
    have hp : 0 ≤ wAbs F (Q s) := Real.sqrt_nonneg _
    linarith only [b.w,b.hw,hp])
  have hd : 8 ≤ delta := by
    change 8 ≤ Peak77.q-Peak77.p
    linarith only [Peak77.q_sharp.1,Peak77.p_sharp.2]
  have hv : 0 ≤ 2*s/delta ∧ 2*s/delta ≤ 1/4 :=
    ⟨div_nonneg (by linarith only [hs.1]) delta_pos.le,
      (div_le_iff₀ delta_pos).mpr (by linarith only [hs.2,hd])⟩
  have he : signal true sr F s * Q s^2 = tame sr s*Q s^2+2*s/delta*(A+B) := by
    change (tame sr s+(-1)*(-2*s)/(delta*Q s^2)*(A+B))*Q s^2=_
    field_simp [delta_pos.ne',v.dom.1.ne']
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos v.dom.1)
  rw [he]
  have hf := mul_le_mul_of_nonneg_left (show A+B ≤ 35000 by linarith only [hu,hw]) hv.1
  have ht : Q s^2 ≤ 1 := by nlinarith only [v.dom.1,b.top]
  linarith only [hf,ht,hv.2,b.tame]

theorem near (h : Positive F l r) (hg : -304/100 ≤ F) (hs : s ∈ Icc l r) :
    s ∈ band :=
  ⟨(upper_limit h.left h.pos (hg.trans_eq h.lo.symm)).1.trans hs.1,
   hs.2.trans (upper_limit h.right (h.pos.trans h.order) (hg.trans_eq h.hi.symm)).2⟩

theorem small (h : Positive F l r) (hg : -304/100 ≤ F) : (r-l)^3/6 ≤ -minor F l r := by
  have he : 1*(r-l)^3/6 ≤ (-value true sr F) r-(-value true sr F) l := by
    apply growth h.order.le
    intro s hs
    have hp := positive_in h hs
    have ht := near h hg hs
    have b := bounds ht hp.1
    have v := make_valid hp hs (lt_of_lt_of_le (by norm_num) b.u) (lt_of_lt_of_le (by norm_num) b.w) b.z
    refine ⟨_,(v.der sr).neg,?_⟩
    have hh := mul_le_mul_of_nonneg_left (sig ht v b)
      ((mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)).trans hp.2)
    linarith only [hh,hp.2]
  rw [←hi_value h sr]
  simp only [Pi.neg_apply,one_mul] at he
  linarith only [he]

theorem low (h : Positive F l r) (hg : -304/100 ≤ F) : F ≤ -1/2 := by
  have hx := near h hg (s:=l) ⟨le_rfl,h.order.le⟩
  have hb := bounds hx h.left
  have hp : Fine77.Fit (Fine77.intI 93294 93400 100000) l := by
    apply Fine77.intF _ _ _ (by norm_num)
    push_cast
    constructor <;> linarith only [hx.1,hx.2]
  have hk := (Marks.KF hp).range (-1) 1 1 (by decide +kernel)
  push_cast at hk
  have hq := Real.log_le_sub_one_of_pos h.left.1
  have hn := Real.log_le_sub_one_of_pos (neg_pos.mpr h.left.2)
  rw [Real.log_neg_eq_log] at hn
  have hd := h.lo
  change Real.log (Q l)+Real.log (K l)/Chart.m=F at hd
  change Real.log (Q l) ≤ Q l-1 at hq
  change Real.log (K l) ≤ -K l-1 at hn
  rw [Chart.m_eq] at hd
  linarith only [hq,hn,hk.1,hb.top,hd]

end
end Lower77.Wall.Plus
