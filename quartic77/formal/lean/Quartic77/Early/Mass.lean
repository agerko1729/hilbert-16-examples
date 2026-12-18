import Quartic77.Early.Contacts
import Quartic77.Exterior.WallBoxes
import Quartic77.Macro.RCFormula
import Quartic77.Macro.LOPower
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- Adapted from Quartic75.Exterior PEEllipseAxis, PEEllipse, PEMass, PEMassBase, PEMassDiff. -/


/-! # Change of variables on the axes of the reference ellipse -/
namespace Early77
noncomputable section
open Quartic77.Fixed Set MeasureTheory
set_option autoImplicit false

theorem eU_cont : Continuous eU := by
  have hr : 0 ≤ Chart.m-2 := by linarith only [Chart.m_bounds.1]
  unfold eU H₂ Quartic77.Fixed.Dyadic.ChordForm.H ue
  fun_prop (disch := positivity)

theorem eW_cont : Continuous eW := by
  have hr : 0 ≤ Chart.m-2 := by linarith only [Chart.m_bounds.1]
  unfold eW H₁ Quartic77.Fixed.Dyadic.ChordForm.H we
  fun_prop (disch := positivity)

namespace Ellipse
open Low77 (X)
open EllipseRef77 (zu zw)

theorem ue_zu (s : ℝ) : ue (zu s) = |s| := by
  rw [ue,← Real.sqrt_sq_eq_abs]
  congr 1
  unfold zu EllipseRef77.A q
  field_simp [Quartic77.Fixed.Dyadic.ChordForm.delta_pos.ne',show (Data.q:ℝ) ≠ 0 by linarith only [Chart.q_bounds.1]]
  unfold Data.q;ring

theorem we_zw (s : ℝ) : we (zw s) = |s| := by
  rw [we,← Real.sqrt_sq_eq_abs]
  congr 1
  unfold zw EllipseRef77.L p
  field_simp [Quartic77.Fixed.Dyadic.ChordForm.delta_pos.ne',show (Data.p:ℝ) ≠ 0 by linarith only [Chart.p_bounds.1]]
  unfold Data.p;ring

theorem x_left (i : Bool) : X i (epX false) < 0 := by
  have h := Low77.Bounds.XF i (Low77.Bounds.EF false)
  have hu := h.range (-1000) (-1) 1000 (by cases i <;> decide +kernel)
  exact lt_of_le_of_lt hu.2 (by norm_num)

theorem x_right (i : Bool) : 0 < X i (epX true) := by
  have h := Low77.Bounds.XF i (Low77.Bounds.EF true)
  have hu := h.range 1 1000 1000 (by cases i <;> decide +kernel)
  exact lt_of_lt_of_le (by norm_num) hu.1

private theorem sign (i j : Bool) {t : ℝ} (ht : t ∈ uIcc 0 (X i (epX j))) :
    t = Center77.sgn j * |t| := by
  cases j
  · rw [uIcc_of_ge (x_left i).le] at ht
    simp [Center77.sgn,abs_of_nonpos ht.2]
  · rw [uIcc_of_le (x_right i).le] at ht
    simp [Center77.sgn,abs_of_nonneg ht.1]

private def row (i : Bool) := if i then eU else eW

private theorem row_cont (i : Bool) : Continuous (row i) := by
  cases i
  · exact eW_cont
  · exact eU_cont

private theorem row_axis (i : Bool) (s : ℝ) :
    row i (Low77.B i s) = (Low77.B i s)^(Chart.m-2:ℝ)*Low77.H i (Low77.B i s)*|s| := by
  cases i <;> simp only [row,Low77.B,Low77.H,Bool.false_eq_true,if_false,if_true,
    eU,eW,ue_zu,we_zw]

private theorem axis (i j : Bool) :
    (∫ s in (0:ℝ)..X i (epX j), EllipseRef77.raw (Low77.B i) (Low77.H i) s) =
      Center77.sgn j * ∫ z in Low77.B i 0..Low77.B i (X i (epX j)), row i z := by
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun s _ => Low77.B_der i s)
    (show ContinuousOn (fun s => 2*Low77.d i*s/Low77.C i) (uIcc 0 (X i (epX j))) by fun_prop)
    (row_cont i).continuousOn,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [EllipseRef77.raw,Function.comp_apply,(Low77.B_der i s).deriv,row_axis]
  linear_combination ((Low77.B i s)^(Chart.m-2:ℝ)*Low77.H i (Low77.B i s)*
    (2*Low77.d i*s/Low77.C i)) * (sign i j hs)

theorem axisU (j : Bool) :
    (∫ s in (0:ℝ)..wallU (epX j), EllipseRef77.raw zu H₂ s) =
      Center77.sgn j * ∫ z in A..Q (epX j), eU z := by
  have he := axis true j
  simp only [X,Low77.B,Low77.H,row,if_true,← (EllipseRef77.epX_Q j).1,
    show zu 0 = A by simp [zu]] at he
  exact he

theorem axisW (j : Bool) :
    (∫ s in (0:ℝ)..wallW (epX j), EllipseRef77.raw zw H₁ s) =
      Center77.sgn j * ∫ z in L..Q (epX j), eW z := by
  have he := axis false j
  simp only [X,Low77.B,Low77.H,row,Bool.false_eq_true,if_false,← (EllipseRef77.epX_Q j).2,
    show zw 0 = L by simp [zw]] at he
  exact he

end Ellipse
end
end Early77

/-! # The difference of peak contributions on the reference ellipse -/
namespace Early77
noncomputable section
open Quartic77.Fixed Set MeasureTheory
set_option autoImplicit false

private theorem end_eq (j : Bool) :
    A^(Chart.m-1:ℝ)*EllipseRef77.ep j = -eu (epX j)
      - Center77.sgn j*(∫ z in A..Q (epX j), eU z)
      + Center77.sgn j*(∫ z in L..Q (epX j), eW z) := by
  have hA := EllipseRef77.A_pos
  have hq := EllipseRef77.epX_Q_pos j
  rw [EllipseRef77.ep_eq_raw,Ellipse.axisU,Ellipse.axisW]
  unfold EllipseRef77.eu eu
  rw [Real.div_rpow hq.le hA.le,Real.div_rpow zero_le_one hA.le,Real.one_rpow,
    ← mul_assoc,Real.rpow_sub_one hA.ne',div_mul_cancel₀ _ hA.ne']
  field_simp [(Real.rpow_pos_of_pos hA Chart.m).ne']

theorem ellipse_eq : S (epX false) = Sp+A^(Chart.m-1:ℝ)*EllipseRef77.reference := by
  rw [EllipseRef77.reference,mul_sub,end_eq true,end_eq false]
  unfold S Sp Yp
  simp only [Center77.sgn,Bool.false_eq_true,if_false,if_true]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (eU_cont.intervalIntegrable (μ:=volume) L (Q (epX true)))
    (eU_cont.intervalIntegrable (μ:=volume) (Q (epX true)) A)
  rw [← h,intervalIntegral.integral_symm (Q (epX true)) A,
    intervalIntegral.integral_symm (Q (epX false)) A]
  ring

end
end Early77

/-! # Exact subtraction of the ellipse contribution in the peak tests -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

def EU (F z : ℝ) := H₂ z/(z^2 * delta * (ue z + uAbs F z))
def EW (F z : ℝ) := H₁ z/(z^2 * delta * (we z + wAbs F z))
def lowZ (F s : ℝ) := a F+(Z F-a F)*s^2
def Dlo (F s : ℝ) := 4*(Z F-a F)*s*uD F (lowZ F s)
def jump (F : ℝ) := Sp / weight F
def base (F : ℝ) := (∫ z in L..Z F, eU z+eW z)/weight F
def low (F : ℝ) := ∫ s in (0:ℝ)..1, Dlo F s
def patch (F : ℝ) := (∫ z in Z F..Y F, EW F z-EU F z) - 2*(∫ z in Y F..Ym, EU F z)
def body (F : ℝ) := jump F + low F - base F + patch F
def wall (F : ℝ) := (∫ x in l F..r F, R x) + B (l F) / K (l F)
def shift (F : ℝ) := (S (r F)-S (epX false))/weight F
def crest (F : ℝ) := 2*((∫ z in Ym..b F, uD F z) - (∫ z in Ym..A, eU z)/weight F)
def top := -2 * (∫ u in (0:ℝ)..-wallU (epX false), H₂ (EllipseRef77.zu u)/(q*(EllipseRef77.zu u)^2))

end
end Early77

/-! # The positions and weights of the endpoint terms -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

open Peak77.Nominal (kAt_eq axis_eq)
variable {F : ℝ}

lemma Ym_bounds : 904/1000 < Ym ∧ Ym < 9046/10000 :=
  Locate.qr ⟨sub_le_self _ (by norm_num),le_rfl⟩

lemma Yp_bounds : 4929/100000 < Yp ∧ Yp < 493/10000 := by
  rw [Yp,Low77.Q_eq]
  change 4929/100000 < 1-d^2-(epX true)^2 ∧ 1-d^2-(epX true)^2 < 493/10000
  constructor <;> nlinarith only [Low77.ep_right.1,Low77.ep_right.2,Peak77.d_sharp.1,Peak77.d_sharp.2]

lemma Good.crest_gt (ht : Good F) : Ym < b F := (Ym_bounds.2.trans Locate.crest.1).trans ht.crest.1

lemma Good.yr_gt (ht : Good F) : Y F < Ym := by
  rw [Ym,Y,Low77.Q_eq,Low77.Q_eq]
  nlinarith only [ht.right.2,Low77.ep_left.2]

lemma Good.kAt_Z (ht : Good F) : kAt F (Z F) = -K (l F) :=
  kAt_eq ht.contacts.left.2 ht.contacts.lo
lemma Good.kAt_Y (ht : Good F) : kAt F (Y F) = -K (r F) :=
  kAt_eq ht.contacts.right.2 ht.contacts.hi
lemma Good.uAbs_Z (ht : Good F) : uAbs F (Z F) = |wallU (l F)| :=
  (axis_eq ht.contacts.left.2 ht.contacts.lo).1
lemma Good.uAbs_Y (ht : Good F) : uAbs F (Y F) = |wallU (r F)| :=
  (axis_eq ht.contacts.right.2 ht.contacts.hi).1

lemma Good.wallU_l (ht : Good F) : 2/10 ≤ |wallU (l F)| := by
  rw [show wallU (l F) = c*l F+e*d by unfold wallU Aux.U c e d Data.c Data.e Data.d; ring]
  apply le_trans _ (neg_le_abs _)
  nlinarith only [Peak77.c_bounds.1,ht.left.2,Peak77.d_bounds.1,Peak77.d_bounds.2,Peak77.e_bounds.2]

lemma Good.wallU_r (ht : Good F) : 1/100 ≤ |wallU (r F)| := by
  rw [show wallU (r F) = c*r F+e*d by unfold wallU Aux.U c e d Data.c Data.e Data.d; ring]
  apply le_trans _ (neg_le_abs _)
  have hh := ht.right.2.trans_le Low77.ep_left.2
  nlinarith only [Peak77.c_bounds.1,hh,Peak77.d_bounds.1,Peak77.d_bounds.2,Peak77.e_bounds.2]

lemma weight_eq {z : ℝ} (F : ℝ) (hz : 0 < z) : z^Chart.m*kAt F z = weight F := by
  rw [Real.rpow_def_of_pos hz,kAt,weight,←Real.exp_add]
  congr 1
  ring

lemma Good.Zp (ht : Good F) : 0 < Z F := ht.turns.pos.trans ht.lower
lemma Good.ZY (ht : Good F) : Z F < Y F := by linarith only [ht.zl,ht.yr]
lemma Good.Y_pos (ht : Good F) : 0 < Y F := ht.Zp.trans ht.ZY


end
end Early77

/-! # Convexity and exact rationalization on the overlap with the ellipse -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

open Quartic77.Fixed.Dyadic.ChordForm (delta_pos)
open Peak77.Nominal (kAt_pos)
variable {F z : ℝ}

lemma k_chord (F : ℝ) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    kAt F (t*a+(1-t)*b) ≤ t*kAt F a+(1-t)*kAt F b := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 ha hb ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul] at h
  let x := Chart.m*(F-Real.log a)
  let y := Chart.m*(F-Real.log b)
  have he : Chart.m*(F-Real.log (t*a+(1-t)*b)) ≤ t*x+(1-t)*y := by
    unfold x y
    linarith only [mul_le_mul_of_nonneg_left h Chart.m_pos.le]
  exact (Real.exp_le_exp.mpr he).trans
    (convexOn_exp.2 (mem_univ x) (mem_univ y) ht.1 (sub_nonneg.mpr ht.2) (by ring))

lemma interpolate {a b : ℝ} (hab : a < b) (hz : z ∈ Icc a b) :
    ∃ t ∈ Icc (0:ℝ) 1, z=t*a+(1-t)*b := by
  have hd := sub_pos.mpr hab
  exact ⟨(b-z)/(b-a),⟨div_nonneg (sub_nonneg.mpr hz.2) hd.le,
    (div_le_one hd).mpr (by linarith only [hz.1])⟩,by field_simp;ring⟩

lemma Good.u_nonneg (ht : Good F) (hz : z ∈ Icc (a F) (b F)) : 0 ≤ q*(1-z)-1-kAt F z := by
  obtain ⟨u,hu,he⟩ := interpolate ht.turns.order hz
  have hk := k_chord F ht.turns.pos (ht.turns.pos.trans ht.turns.order) hu
  rw [←ht.turns.lo,←ht.turns.hi] at hk
  rw [he]
  linarith only [hk]

lemma Good.u_eq (ht : Good F) (hz : z ∈ Icc (a F) (b F)) :
    uD F z = eU z/weight F - EU F z := by
  have hv := ht.u_nonneg hz
  have hp := kAt_pos F z
  have hd := delta_pos
  have he : 0 < (q*(1-z)-1)/delta := div_pos (by linarith only [hv,hp]) hd
  have hf : 0 ≤ (q*(1-z)-1-kAt F z)/delta := div_nonneg hv hd.le
  have hx : 0 < ue z+uAbs F z :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr he) (Real.sqrt_nonneg _)
  have hq : delta*((ue z)^2-(uAbs F z)^2)=kAt F z := by
    rw [ue,uAbs,Real.sq_sqrt he.le,Real.sq_sqrt hf]
    field_simp
    ring
  have hs := ht.turns.pos.trans_le hz.1
  rw [uD,eU,EU,←weight_eq F hs,Real.rpow_sub hs,Real.rpow_two]
  field_simp
  linear_combination -H₂ z * hq

lemma Good.w_eq (ht : Good F) (hz : a F ≤ z) :
    wD F z = eW z/weight F + EW F z := by
  have hp := kAt_pos F z
  have hd := delta_pos
  have hv : 0 < 1-p+p*z := by
    nlinarith only [ht.small,hz,Peak77.p_bounds.1,Peak77.p_bounds.2]
  have he := div_pos hv hd
  have hf := div_pos (add_pos hv hp) hd
  have hx : 0 < we z+wAbs F z := add_pos (Real.sqrt_pos.mpr he) (Real.sqrt_pos.mpr hf)
  have hq : delta*((wAbs F z)^2-(we z)^2)=kAt F z := by
    rw [we,wAbs,Real.sq_sqrt he.le,Real.sq_sqrt hf.le]
    field_simp
    ring
  have hs := ht.turns.pos.trans_le hz
  rw [wD,eW,EW,←weight_eq F hs,Real.rpow_sub hs,Real.rpow_two]
  field_simp
  linear_combination H₁ z * hq

end
end Early77
