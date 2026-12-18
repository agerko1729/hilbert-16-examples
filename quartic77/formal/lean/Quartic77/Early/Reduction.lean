import Quartic77.Early.Mass
import Quartic77.Exterior.PKWall
import Quartic77.Macro.Levels
import Quartic77.Macro.LOAxisBase
import Mathlib.Analysis.Complex.ExponentialBounds

/- Adapted from Quartic75.Exterior PEBaseWall, PEReduction, PEReference. -/


/-! # The common wall primitive and the normalized endpoint terms -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

open Quartic77.Fixed.Dyadic MeasureTheory
open ChordForm (wallPsi primitive)
open Late77 (T_der K_der Q_der T' num omega corrected)
variable {F t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

private def adjust (t : ℝ) :=
  Aux.T t/(Chart.m*Q t*K t) - (Data.g:ℝ)*Chart.m/Q t

private theorem adjust_der (hq : 0 < Q t) (hk : K t < 0) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne)
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,Late77.num,Pi.mul_apply]
  field_simp [show Late77.K t ≠ 0 from hk.ne,hk.ne]
  ring

open PK77 (R_cont corrected_cont)

private theorem psi_cont (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt wallPsi t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne
  have hd := mul_ne_zero hq' hk'
  rw [show wallPsi = fun t =>
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) from funext psi_eq]
  unfold omega K' Q' Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)


theorem Good.wall_pos (ht : Good F) (hh : t ∈ uIcc (l F) (r F)) : 0 < Q t ∧ K t < 0 := by
  rw [uIcc_of_le ht.contacts.order.le] at hh
  constructor
  · rw [Low77.Q_eq]
    change 0 < 1-d^2-t^2
    nlinarith only [ht.left.1,hh.1,hh.2,ht.contacts.neg,Peak77.d_bounds.1,Peak77.d_bounds.2]
  · rw [←neg_pos,Locate.Kfact]
    have h₁ := sub_pos.mpr (hh.2.trans_lt ht.right.2)
    have h₂ := sub_pos.mpr ((hh.2.trans_lt ht.right.2).trans Low77.ep_order)
    have hp := Contact.a_pos
    positivity

theorem Good.R_int (ht : Good F) : IntervalIntegrable R volume (l F) (r F) :=
  ContinuousOn.intervalIntegrable fun _ hh =>
    (R_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt

theorem Good.corrected_eq (ht : Good F) (c : ℝ) :
    (∫ t in l F..r F, corrected c t) = ∫ t in l F..r F, R t := by
  have hb : IntervalIntegrable (corrected c) volume (l F) (r F) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (corrected_cont c (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have hd (t : ℝ) (hh : t ∈ uIcc (l F) (r F)) :
      HasDerivAt (fun t => c*Chart.m*Contact.height t) (R t-corrected c t) t := by
    obtain ⟨hq,hk⟩ := ht.wall_pos hh
    have h := ((Q_der t).log hq.ne').add (((K_der t).log hk.ne).div_const Chart.m)
    apply (h.const_mul (c*Chart.m)).congr_deriv
    unfold corrected
    field_simp [Chart.m_pos.ne']
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ht.R_int.sub hb)
  rw [intervalIntegral.integral_sub ht.R_int hb,ht.contacts.hi,ht.contacts.lo,sub_self] at hi
  linarith only [hi]


private lemma marker (hq : 0 < Q t) (_hk : K t < 0) :
    Peak77.Nominal.wallBase t - adjust t = B t/K t := by
  have hm := Chart.m_pos
  unfold Peak77.Nominal.wallBase Peak77.Nominal.base adjust B
  change ChordForm.E (Q t) (wallU t) (wallW t)/(Q t*K t) - (Data.g:ℝ)*Chart.m/Q t - _ = _
  field_simp
  ring

theorem Good.wall_eq (ht : Good F) :
    (∫ t in l F..r F, wallPsi t) + Peak77.Nominal.wallBase (l F) - Peak77.Nominal.wallBase (r F) =
      wall F + eu (r F) / weight F := by
  have hp : IntervalIntegrable wallPsi volume (l F) (r F) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (psi_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have ha (t : ℝ) (hh : t ∈ uIcc (l F) (r F)) :=
    adjust_der (ht.wall_pos hh).1 (ht.wall_pos hh).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt ha (hp.sub ht.R_int)
  rw [intervalIntegral.integral_sub hp ht.R_int] at hi
  have hl := marker ht.contacts.left.1 ht.contacts.left.2
  have hr := marker ht.contacts.right.1 ht.contacts.right.2
  have hh : eu (r F)/weight F = - (B (r F)/K (r F)) := by
    rw [←weight_eq F ht.Y_pos,ht.kAt_Y,Y,eu]
    have hq : 0 < Q (r F) := ht.Y_pos
    have hk : K (r F) ≠ 0 := ht.contacts.right.2.ne
    field_simp
  rw [wall,hh]
  linarith only [hi,hl,hr]

end
end Early77

/-! # The exact residual identity on the three early peak windows -/

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

open MeasureTheory
open Peak77.Nominal (uD_cont wD_cont prim prim_diff)
variable {F : ℝ}

lemma lowZ_der (F s : ℝ) : HasDerivAt (lowZ F) (2*(Z F-a F)*s) s := by
  apply (((((hasDerivAt_id' s).pow 2).const_mul (Z F-a F)).const_add (a F))).congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

namespace Good
variable (ht : Good F)
include ht

lemma low_eq : low F = 2*(∫ z in a F..Z F, uD F z) := by
  have he : ContinuousOn (uD F) (lowZ F '' uIcc (0:ℝ) 1) := by
    rintro _ ⟨s,_,rfl⟩
    exact (uD_cont F (add_pos_of_pos_of_nonneg ht.turns.pos
      (mul_nonneg (sub_nonneg.mpr ht.lower.le) (sq_nonneg s)))).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (fun s _ => lowZ_der F s)
    (show ContinuousOn (fun s => 2*(Z F-a F)*s) (uIcc (0:ℝ) 1) by fun_prop) he
  simp only [Function.comp_apply] at h
  rw [show lowZ F 0 = a F by unfold lowZ;ring,show lowZ F 1 = Z F by unfold lowZ;ring] at h
  rw [←h,←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (by intro s _;unfold Dlo;ring)

lemma payload :
    (∫ z in Z F..Y F, EW F z-EU F z) =
      (∫ z in Z F..Y F, uD F z) + (∫ z in Z F..Y F, wD F z) -
        ((∫ z in Z F..Y F, eU z)+(∫ z in Z F..Y F, eW z))/weight F := by
  have hd (z : ℝ) (hz : z ∈ uIcc (Z F) (Y F)) : z ∈ Icc (a F) (b F) := by
    rw [uIcc_of_le ht.ZY.le] at hz
    exact ⟨ht.lower.le.trans hz.1,hz.2.trans ht.upper.le⟩
  have hi : IntervalIntegrable (uD F) volume (Z F) (Y F) := ContinuousOn.intervalIntegrable
    (fun z hz => (uD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hj : IntervalIntegrable (wD F) volume (Z F) (Y F) := ContinuousOn.intervalIntegrable
    (fun z hz => (wD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hu := eU_cont.intervalIntegrable (μ:=volume) (Z F) (Y F)
  have hv := eW_cont.intervalIntegrable (μ:=volume) (Z F) (Y F)
  calc
    _ = ∫ z in Z F..Y F, (uD F z+wD F z)-(eU z+eW z)/weight F :=
      intervalIntegral.integral_congr (by
        intro z hz;dsimp only;rw [ht.u_eq (hd z hz),ht.w_eq (hd z hz).1];ring)
    _ = _ := by
      rw [intervalIntegral.integral_sub (hi.add hj) ((hu.add hv).div_const _),
        intervalIntegral.integral_add hi hj,intervalIntegral.integral_div,intervalIntegral.integral_add hu hv]

lemma bridge :
    (∫ z in Y F..Ym, EU F z) = (∫ z in Y F..Ym, eU z)/weight F - ∫ z in Y F..Ym, uD F z := by
  have hd (z : ℝ) (hz : z ∈ uIcc (Y F) Ym) : z ∈ Icc (a F) (b F) := by
    rw [uIcc_of_le ht.yr_gt.le] at hz
    exact ⟨ht.lower.le.trans (ht.ZY.le.trans hz.1),hz.2.trans ht.crest_gt.le⟩
  have hi : IntervalIntegrable (uD F) volume (Y F) Ym := ContinuousOn.intervalIntegrable
    (fun z hz => (uD_cont F (ht.turns.pos.trans_le (hd z hz).1)).continuousWithinAt)
  have hu := eU_cont.intervalIntegrable (μ:=volume) (Y F) Ym
  calc
    _ = ∫ z in Y F..Ym, eU z/weight F-uD F z :=
      intervalIntegral.integral_congr (by intro z hz; dsimp only; rw [ht.u_eq (hd z hz)];ring)
    _ = _ := by rw [intervalIntegral.integral_sub (hu.div_const _) hi,intervalIntegral.integral_div]

theorem test_eq : test F = body F + wall F + shift F + Early77.crest F + Low77.ref F := by
  have hL := EllipseRef77.L_pos
  have hA := EllipseRef77.A_pos
  have ha := ht.turns.pos
  have hb := ha.trans ht.turns.order
  have hZ := ht.Zp
  have hY := ht.Y_pos
  have hM := hY.trans ht.yr_gt
  have U {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (∫ z in x..y, eU z) = prim eU y - prim eU x :=
    prim_diff (fun _ => eU_cont.continuousAt) hx hy
  have W {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (∫ z in x..y, eW z) = prim eW y - prim eW x :=
    prim_diff (fun _ => eW_cont.continuousAt) hx hy
  have D {x y : ℝ} (hx : 0 < x) (hy : 0 < y) := prim_diff (uD_cont F) hx hy
  unfold test Peak77.Nominal.test h
  simp only [sub_sub_cancel,Bool.false_eq_true,if_false]
  change Peak77.Nominal.lower F (a F) (b F) (l F) (r F) = _
  rw [Peak77.Nominal.lower,ht.wall_eq,body,ht.low_eq,jump,base,patch,ht.payload,ht.bridge,
    shift,ellipse_eq,Early77.crest,Low77.ref,S,
    intervalIntegral.integral_add (eU_cont.intervalIntegrable _ _) (eW_cont.intervalIntegrable _ _)]
  change wall F + eu (r F)/weight F + (∫ z in a F..b F,uD F z) + (∫ z in Y F..b F,uD F z) +
    (∫ z in a F..Z F,uD F z)+(∫ z in Z F..Y F,wD F z) = _
  rw [show Q (r F) = Y F from rfl,D ha hb,D hY hb,D ha hZ,D hZ hY,D hY hM,D hM hb,
    U hL hZ,U hZ hY,U hY hM,U hL hA,U hY hA,U hM hA,W hL hZ,W hZ hY,W hL hY]
  ring

end Good


end
end Early77

/-! # Decay of the calibrated ellipse term at the peak heights -/
namespace Early77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

theorem ref_der (F : ℝ) : HasDerivAt Low77.ref (-Chart.m*Low77.ref F) F := by
  have hp := (Low77.weight_pos F).ne'
  apply ((hasDerivAt_const F (EllipseRef77.A^(Chart.m-1:ℝ)*EllipseRef77.reference)).div
    (Low77.weight_der F) hp).congr_deriv
  unfold Low77.ref
  field_simp
  ring

theorem Window.ref_error (ht : Window F) : |Low77.ref F| ≤ 1/10^60 := by
  have hr : 2/1000 ≤ Real.exp (F-1) := by
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    linarith only [ht.1,Real.exp_one_lt_three]
  have hF : -10 ≤ F-1 := by
    by_contra! hn
    have hv : Real.exp F < Real.exp (-5) := Real.exp_lt_exp.mpr (by linarith only [hn])
    rw [Real.exp_neg,←one_div] at hv
    have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<140) Low77.exp_five
    linarith only [hv,hb,ht.1]
  have hh : |Low77.ref (F-1)| ≤ 1 :=
    abs_le.mpr ⟨Low77.ref_small hF,le_trans (Low77.ref_neg _).le zero_le_one⟩
  have hm : (10:ℝ)^60 ≤ Real.exp Chart.m := calc
    _ ≤ (2:ℝ)^200 := by norm_num
    _ ≤ (Real.exp 1)^200 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
    _ ≤ Real.exp Chart.m := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [Chart.m_bounds.1]
  have he : Low77.ref (F-1) = Low77.ref F * Real.exp Chart.m := by
    unfold Low77.ref weight
    rw [mul_sub,mul_one,Real.exp_sub]
    field_simp
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)] at hh
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans hh)

theorem Window.ref_slope (ht : Window F) : |deriv Low77.ref F| ≤ 1/10^8 := by
  rw [(ref_der F).deriv,abs_mul,abs_neg,abs_of_pos Chart.m_pos]
  exact (mul_le_mul Chart.m_bounds.2.le ht.ref_error (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end Early77
