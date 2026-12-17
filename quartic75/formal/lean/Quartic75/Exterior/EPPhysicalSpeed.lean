import Quartic75.Exterior.EPPhysicalPolar

/-! # Continuity of the change of time -/
namespace Peak75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ} {u : ℝ → ℝ}

private theorem X_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => X j true z (u z)) s :=
  (Polar.X_smooth j true).continuous.continuousAt.comp_of_eq (continuousAt_id.prodMk hu) rfl

private theorem comp_three {f : ℝ → ℝ → ℝ} {v x : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (v s,x s))
    (hv : ContinuousAt v s) (hx : ContinuousAt x s) :
    ContinuousAt (fun z => f (v z) (x z)) s ∧
    ContinuousAt (fun z => d1 f (v z) (x z)) s ∧
    ContinuousAt (fun z => d2 f (v z) (x z)) s := by
  have h := hv.prodMk hx
  exact ⟨hf.continuousAt.comp_of_eq h rfl, (d1_smooth hf).continuousAt.comp_of_eq h rfl,
    (d2_smooth hf).continuousAt.comp_of_eq h rfl⟩

private theorem W_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => W j (V z (u z)) (X j true z (u z))) s ∧
    ContinuousAt (fun z => Wv j (V z (u z)) (X j true z (u z))) s ∧
    ContinuousAt (fun z => Wu j (V z (u z)) (X j true z (u z))) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  unfold Wv Wu
  exact comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (Coords.W_smooth ht) hv (X_cont j hu)

private theorem Uy_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => Uy j true (V z (u z)) (Y z (u z))) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hS' := (stretch_smooth true).continuous_deriv (by norm_num)
  cases j
  · exact (hv.sub continuousAt_const).mul ((hS'.continuousAt.comp hy).div_const _)
  · exact continuousAt_const

private theorem Uv_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun t => Uv j true (Y t (u t))) s := by
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hS := (stretch_smooth true).continuous
  cases j
  · exact ((hS.continuousAt.comp hy).div_const _).sub continuousAt_const
  · exact continuousAt_const

private theorem cart_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => cart j z (u z)) s := by
  have hx := X_cont j hu
  have hw := (W_cont hu ht).1
  exact ((hx.const_mul c).add (hw.const_mul e)).prodMk ((hx.const_mul (-e)).add (hw.const_mul c))

private theorem radial_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => radial j z (u z)) s := by
  have hV := Uv_cont j hu
  have hU := Uy_cont j hu
  obtain ⟨h1,h2⟩ := (W_cont hu ht).2
  have hb : ContinuousAt (fun z => Xr j true z (u z)) s :=
    (hV.mul Real.continuous_cos.continuousAt).add (hU.mul Real.continuous_sin.continuousAt)
  have hh := (h1.mul Real.continuous_cos.continuousAt).add (h2.mul hb)
  exact ((hb.const_mul c).add (hh.const_mul e)).prodMk ((hb.const_mul (-e)).add (hh.const_mul c))

theorem speed_cont (hu : ContinuousAt u s) (ht : On j s (u s))
    (hf : form (cart j s (u s)) (radial j s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed j z (u z)) s := by
  have hU := Uy_cont j hu
  have h1 := (W_cont hu ht).2.1
  have hp := cart_cont hu ht
  have hr := radial_cont hu ht
  have hdet : ContinuousAt (fun z => det j z (u z)) s := (h1.mul hU).neg.mul hu
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_ne ht)) hf

end
end Peak75.Physical
