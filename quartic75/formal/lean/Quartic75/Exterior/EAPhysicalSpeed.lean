import Quartic75.Exterior.EAPhysicalPolar

/-! # Continuity of the change of time -/
namespace Annular75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ} {u : ℝ → ℝ}

private theorem X_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => X j true z (u z)) s := by
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  exact (Fan.smooth true).continuous.continuousAt.comp hy

private theorem comp_three {f : ℝ → ℝ → ℝ} {v x : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (v s,x s))
    (hv : ContinuousAt v s) (hx : ContinuousAt x s) :
    ContinuousAt (fun z => f (v z) (x z)) s ∧
    ContinuousAt (fun z => d1 f (v z) (x z)) s ∧
    ContinuousAt (fun z => d2 f (v z) (x z)) s := by
  have h := hv.prodMk hx
  exact ⟨hf.continuousAt.comp_of_eq h rfl, (d1_smooth hf).continuousAt.comp_of_eq h rfl,
    (d2_smooth hf).continuousAt.comp_of_eq h rfl⟩

theorem speed_cont (hu : ContinuousAt u s) (ht : On j s (u s))
    (hf : form (cart j s (u s)) (radial j s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed j z (u z)) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hfan : Continuous (fanY true) := by
    have he : fanY true = deriv (fan true) := funext (fun t => (Fan.der true t).deriv.symm)
    rw [he]
    exact (Fan.smooth true).continuous_deriv (by norm_num)
  have hY : ContinuousAt (fun z => fanY true (Y z (u z))) s := hfan.continuousAt.comp hy
  have hx := X_cont j hu
  obtain ⟨hx0,hx1,hx2⟩ := comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (x_smooth ht) hv hx
  obtain ⟨hy0,hy1,hy2⟩ := comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (y_smooth ht) hv hx
  have hp : ContinuousAt (fun z => cart j z (u z)) s := hx0.prodMk hy0
  have hR : ContinuousAt (fun z => Xr j true z (u z)) s := hY.mul Real.continuous_sin.continuousAt
  have hC : ContinuousAt (fun z => -Real.cos z) s := Real.continuous_cos.continuousAt.neg
  have hr : ContinuousAt (fun z => radial j z (u z)) s :=
    ((hx1.mul hC).add (hx2.mul hR)).prodMk ((hy1.mul hC).add (hy2.mul hR))
  have hdet : ContinuousAt (fun z => det j z (u z)) s :=
    ((((hx1.mul hy2).sub (hx2.mul hy1)).neg).mul hY).mul hu
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_ne ht)) hf

end
end Annular75.Physical
