import Quartic77.Upper.Chord.WLocal
import Quartic77.Upper.Chord.WCurl

/-! # Controlling the derivative with the extended primitive -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

open Cap77 (d1 d2)
def endpoint (h x : ℝ) := A x (Y h x) - P x (Y h x)

variable {h x y : ℝ}

private theorem row_smooth (p : List ℤ) (x : ℝ) : ContDiffAt ℝ 1 (Tangency.IntPoly.eval p) x := by
  induction p with
  | nil => exact contDiffAt_const
  | cons h l ih => exact contDiffAt_const.add (contDiffAt_id.mul ih)

private theorem bi_smooth (p : Bi) (x y : ℝ) : ContDiffAt ℝ 1 (uncurry (Bi.eval p)) (x,y) := by
  induction p with
  | nil => exact contDiffAt_const
  | cons h l ih => exact ((row_smooth h x).comp (x,y) contDiffAt_fst).add (contDiffAt_snd.mul ih)

private theorem p_smooth (x y : ℝ) : ContDiffAt ℝ 1 (uncurry P) (x,y) := by
  have hh : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (u z.1,v z.2)) (x,y) := by
    unfold u v;fun_prop
  exact ((bi_smooth primitive (u x) (v y)).comp
    (f := fun z : ℝ × ℝ => (u z.1,v z.2)) (x,y) hh).div_const (M:ℝ)

theorem Rect.ep_smooth (e : Rect h x) : ContDiffAt ℝ 1 (endpoint h) x := by
  have hy : ContDiffAt ℝ 1 (Y h) x := e.smooth.comp (f := fun t => (h,t)) x (by fun_prop)
  exact (e.patch.near.smooth.1.sub (p_smooth x (Y h x))).comp
    (f := fun t => (t,Y h t)) x (contDiffAt_id.prodMk hy)

theorem Rect.identity (e : Rect h x) :
    d1 E h x - deriv (endpoint h) x =
      defect x (Y h x) / real Word.X x (Y h x) := by
  let y := Y h x
  have hn := e.patch.near
  have hb := Cap77.along (x := fun _ => x) (y := fun z => Y z x)
    hn.smooth.2.1.differentiableAt_one (hasDerivAt_const h x) e.vertical
  have he := (hb.const_sub (omega x)).deriv
  change d1 E h x = _ at he
  have ha := Cap77.along (x := fun z => z) (y := Y h)
    hn.smooth.1.differentiableAt_one (hasDerivAt_id' x) e.horizontal
  have hp := primitive_deriv (hasDerivAt_id' x) e.horizontal
  have hder := (ha.sub hp).deriv
  change deriv (endpoint h) x = _ at hder
  have ht : Fx x y / Fy x y = real Word.Y x y / real Word.X x y := by
    have h₁ : D x y ≠ 0 := hn.Dn
    have h₂ : Ry x y ≠ 0 := hn.Rn
    rw [wordX,wordY,Fx,Fy];field_simp
  have hw : real Word.X x y ≠ 0 := ne_of_gt (zero_lt_one.trans hn.X)
  rw [he,hder]
  calc
    _ = -(d1 A x y - d2 A x y*(Fx x y / Fy x y)-d2 B x y/Fy x y) +
        (Dx x y - (Fx x y / Fy x y)*Dy x y) := by unfold y; ring
    _ = - (real Word.F x y/real Word.X x y) +
        (Dx x y - (real Word.Y x y/real Word.X x y)*Dy x y) := by
      rw [show d1 A x y - d2 A x y*(Fx x y/Fy x y)-d2 B x y/Fy x y = _ from hn.curl,ht]
    _ = defect x y / real Word.X x y := by unfold defect;field_simp;ring

private theorem partial_cont (e : Rect h x) : ContinuousAt (d1 E h) x := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry E) p (1,0)) (h,x) :=
    (e.E_smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hg : ContinuousAt (uncurry (d1 E)) (h,x) := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [e.eventually] with p hp
    exact Cap77.d1_eq hp.E_smooth.differentiableAt_one
  exact hg.comp (f := fun t => (h,t)) (continuousAt_const.prodMk continuousAt_id)

theorem slope_radius {C : ℝ} (hh : h ∈ band)
   (hr : ∀ x ∈ Icc (L h) (R h), |defect x (Y h x)| ≤ C) :
    |deriv test h + (P (R h) wall - P (L h) wall)| ≤ C*(R h-L h) := by
  have he := endpoints hh
  have hab := he.contacts.ab.le
  let f := d1 E h
  let g := deriv (endpoint h)
  have hf : IntervalIntegrable f volume (L h) (R h) :=
    ContinuousOn.intervalIntegrable_of_Icc hab (fun _ hx => (partial_cont
      (rect_chord hh hx)).continuousWithinAt)
  have hg : IntervalIntegrable g volume (L h) (R h) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro x hx
    have hc : ContinuousAt (deriv (endpoint h)) x :=
      ((rect_chord hh hx).ep_smooth.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact hc.continuousWithinAt
  have ht : (∫ x in L h..R h, g x) = endpoint h (R h) - endpoint h (L h) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hg
    rw [uIcc_of_le hab]
    exact fun _ hx => (rect_chord hh hx).ep_smooth.differentiableAt_one.hasDerivAt
  have hc : (∫ x in L h..R h, f x-g x) =
      deriv test h + (P (R h) wall - P (L h) wall) := by
    rw [intervalIntegral.integral_sub hf hg,ht,(local_deriv hh).deriv]
    unfold endpoint Leibniz.integral f
    rw [leftwall hh,rightwall hh]
    ring
  have hl (x : ℝ) (hx : x ∈ uIoc (L h) (R h)) : ‖f x-g x‖ ≤ C := by
    rw [uIoc_of_le hab] at hx
    have h' := Ioc_subset_Icc_self hx
    have e := rect_chord hh h'
    have hn := e.patch.near.X
    change |d1 E h x - deriv (endpoint h) x| ≤ C
    rw [e.identity,abs_div,abs_of_pos (zero_lt_one.trans hn)]
    exact (div_le_self (abs_nonneg _) hn.le).trans (hr _ h')
  have hz := intervalIntegral.norm_integral_le_of_norm_le_const hl
  rw [hc,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hz
  exact hz


end
end Quartic77.Chord.Wide
