import Quartic77.Upper.Chord.Unique

/-! # Exclusion at the lower end of the divided launch -/
namespace Low77.Exact
open Center77.Upper Quartic77.Fixed Set Mid
noncomputable section
variable {F : ℝ}

def S (F : ℝ) := test F+deriv test F/2789

theorem S_eq (h : Good F) :
    S F = diff cut F - diff (fun t => (Data.g:ℝ)/Q t) F + total A true F - total A false F := by
  rw [S,h.slope_eq,Chart.m_eq,diff_mass_eq (fun i => As_cont i F)]
  ring

structure Far (F : ℝ) : Prop where
  range : F ∈ domain
  top : F ≤ -30

theorem Far.tiny (hf : Far F) : Real.exp F ≤ 1/100 :=
  tiny_of_low (by linarith only [hf.top])

theorem Far.contacts (hf : Far F) :
    Center77.Nominal.Contacts (Chart.T-F) (x false F) (x true F) :=
  Center77.Nominal.contacts (Center77.Scalar.launch_subset hf.range)

theorem Far.loc (hf : Far F) (j : Bool) : |x j F-epX j| ≤ 1/10^12 :=
  (location (hf.tiny.trans (by norm_num)) hf.contacts j).trans (by norm_num)

theorem Far.good (hf : Far F) : Good F :=
  ⟨hf.contacts,by linarith only [(abs_le.mp (hf.loc false)).2,ep_left.2],
    by linarith only [(abs_le.mp (hf.loc true)).1,ep_right.1],hf.range⟩

theorem Far.U_bound (h : Far F) : |total A true F| ≤ 191 := by
  obtain ⟨ul,ur⟩ := u_minus (h.loc false)
  obtain ⟨vl,vr⟩ := u_plus (h.loc true)
  have ho : X true (x false F) ≤ X true (x true F) := by linarith only [ur,vl]
  have hb (s : ℝ) (hs : s ∈ Icc (X true (x false F)) (X true (x true F))) :
      1/100 ≤ B true s ∧ Real.exp F ≤ 985/1000 * B true s := by
    have hh := B_end.trans (B_down (u:=s) (abs_le.mpr
      ⟨by linarith only [ul,hs.1],hs.2.trans vr⟩))
    constructor <;> linarith only [hh,h.tiny]
  have hd := int_diff ho ((As_cont true F).intervalIntegrable _ _) (U_int ul vr ho)
    (fun s hs => A_approx (hb s hs).1 (hb s hs).2)
  have ht := Cap77.Geom.plus hd (u_mass (h.loc false) (h.loc true))
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith only [ul,vr])

theorem Far.W_bound (h : Far F) : total A false F ≤ 511501 := by
  obtain ⟨ul,ur⟩ := w_minus (h.loc false)
  obtain ⟨vl,vr⟩ := w_plus (h.loc true)
  have ho : X false (x false F) ≤ X false (x true F) := by linarith only [ul,vl]
  have hb (s : ℝ) : 1/100 ≤ B false s ∧ Real.exp F ≤ 985/1000 * B false s := by
    constructor <;> linarith only [B_low s,h.tiny]
  have hd := int_diff ho ((As_cont false F).intervalIntegrable _ _) (Prim.cont.intervalIntegrable _ _)
    (fun s _ => A_approx (hb s).1 (hb s).2)
  have hm := w_mass (h.loc false) (h.loc true)
  unfold total
  linarith only [(abs_le.mp hd).2,ur,vr,hm.2]

open Bounds in
theorem head_bound (hf : ∀ j, |x j F-epX j| ≤ 1/10^12) :
    diff (fun t => (Data.g:ℝ)/Q t) F ≤ 8 := by
  have h₁ := gF.div (QF (stripF (hf true))) (by decide +kernel)
  have h₂ := gF.div (QF (stripF (hf false))) (by decide +kernel)
  have h := (h₁.sub h₂).range 70 80 10 (by decide +kernel)
  push_cast at h
  unfold diff
  linarith only [h.2]

open Fractions.Bound in
theorem Far.sign (hf : Far F) : 1 ≤ S F := by
  have h : diff cut F = Fractions.alpha*F + intercept (fun j => x j F) :=
    Fractions.cut_eq hf.good
  rw [S_eq hf.good,h]
  have ha := mul_le_mul_of_nonpos_right alpha_bounds.2 (show F ≤ 0 by linarith only [hf.top])
  linarith only [ha,hf.top,(intercept_bounds hf.loc).1,head_bound hf.loc,
    (abs_le.mp hf.U_bound).1,hf.W_bound]

theorem Far.negative (hf : Far F) : test F ≤ -1 := by
  have hp := (bottom (F:=-30) le_rfl (by norm_num)).1.2
  have h₀ : test (-30) + 1 ≤ 0 := by linarith only [hp,ref_large]
  let f := fun s => Real.exp (2789*s)*(test s+1)
  have hr (s : ℝ) (hs : s ∈ Icc F (-30)) : Far s := by
    refine ⟨?_,hs.2⟩
    have hu := (early (F:=-30) le_rfl (by norm_num)).good.range
    have hv := hf.good.range
    change 2/10^37 < Chart.T-s ∧ Chart.T-s < 32
    exact ⟨by linarith only [hu.1,hs.2],by linarith only [hv.2,hs.1]⟩
  have hd (s : ℝ) (hs : s ∈ Icc F (-30)) :
      HasDerivAt f (Real.exp (2789*s)*(2789*(S s+1))) s := by
    have hj := (hr s hs).good.test_has.differentiableAt.hasDerivAt.add_const 1
    apply ((((hasDerivAt_id' s).const_mul 2789).exp).mul hj).congr_deriv
    unfold S
    ring
  have hm : MonotoneOn f (Icc F (-30)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s (interior_subset hs)).deriv]
    exact mul_nonneg (Real.exp_pos _).le (by linarith only [(hr s (interior_subset hs)).sign])
  have hh := hm ⟨le_rfl,hf.top⟩ ⟨hf.top,le_rfl⟩ hf.top
  have he : test F+1 ≤ 0 := nonpos_of_mul_nonpos_right
    (hh.trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h₀)) (Real.exp_pos _)
  linarith only [he]

end
end Low77.Exact
