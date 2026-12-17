import Quartic77.Upper.Detect.Rotation
import Quartic77.Upper.Detect.Clamp

/-! Uniqueness and orientation of the two crossings of the peak axis. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
variable {Γ : Set Plane} {l : ChartLoop Γ} {i k : Bool} {F : ℝ}
def axisTrigger (l : ChartLoop Γ) (k : Bool) (t : ℝ) := -sign k*𝒰 l t
theorem at_zero {t : ℝ} (ht : axisTrigger l k t=0) : 𝒰 l t=0 :=
  (mul_eq_zero.mp ht).resolve_left (neg_ne_zero.mpr (sign_nz k))
variable (h : Track l F) (s : Face l i)
include h s
local notation "g" => axisTrigger l k
local notation "z₀" => sign i*R true

theorem axis_match_side {t : ℝ} (ht : g t=0) : 0 < (sign k*(𝒲 l t-z₀))*deriv g t := by
  have hu := h.forward s (at_zero ht)
  have hd : deriv g t= -sign k*U (l.V t).1 (l.V t).2 := ((du l t).const_mul (-sign k)).deriv
  rw [hd,show ∀ w v:ℝ,(sign k*(w-z₀))*(-sign k*v)=(sign k)^2*((z₀-w)*v) by intros;ring,sign_sq,one_mul]
  exact hu

theorem axis_section {t u r : ℝ} (ht : g t=0) (hu : g u=0)
    (hs₁ : 0 < r*(𝒲 l t-z₀)) (hs₂ : 0 < r*(𝒲 l u-z₀)) : l.z t = l.z u := by
  have ht' := at_zero ht
  have hu' := at_zero hu
  have hp (v : ℝ) (h₁ : ((frame l).z v).1=0) (h₂ : ((frame l).z v).2∈uIcc (𝒲 l t) (𝒲 l u)) :
      0 < -r*((frame l).V v).1 := by
    have h₃ : 0 < r*(𝒲 l v-z₀) := interior_sign hs₁ hs₂ h₂
    exact same_dir (h.forward s h₁) (show 0 < -r*(z₀-𝒲 l v) by linarith only [h₃])
  have h₃ : (0,𝒲 l t)∈range (frame l).z := ⟨t,Prod.ext ht' rfl⟩
  have h₄ : (0,𝒲 l u)∈range (frame l).z := ⟨u,Prod.ext hu' rfl⟩
  exact rot_inj (Prod.ext (ht'.trans hu'.symm)
    ((frame l).section_unique ordConnected_uIcc left_mem_uIcc right_mem_uIcc h₃ h₄ hp))

theorem trigger_axis (hf : 0 < sign k*𝒰 l 0) : Trigger l.T g := by
  have h₀ : g 0 < 0 := by unfold axisTrigger;linarith only [hf]
  have he : g l.T=g 0 := by unfold axisTrigger 𝒰 ChartLoop.x ChartLoop.y;rw [l.toLoop.ends]
  refine ⟨l.pos,continuous_const.mul (frame l).continuous.fst,h₀,he.trans_lt h₀,
    fun t ht => right_ne_zero_of_mul (axis_match_side h s ht).ne',?_⟩
  intro t ht u hu ha hb hi
  have inj := l.toLoop.injective 0
  rw [zero_add] at inj
  apply inj (Ioo_subset_Ico_self ht) (Ioo_subset_Ico_self hu)
  have hu := axis_match_side h s ha
  have hv := axis_match_side h s hb
  by_cases hs : 0 < deriv g t
  · exact axis_section h s ha hb (pos_of_mul_pos_left hu hs.le) (pos_of_mul_pos_left hv (hi.mp hs).le)
  have hu' := neg_of_mul_pos_left hu (le_of_not_gt hs)
  have hv' := neg_of_mul_pos_left hv (le_of_not_gt (mt hi.mpr hs))
  exact axis_section (r:= -sign k) h s ha hb (by linarith only [hu']) (by linarith only [hv'])

def Outer (l : ChartLoop Γ) (i : Bool) (t : ℝ) := 𝒰 l t=0 ∧ R true < sign i*𝒲 l t
def Inner (l : ChartLoop Γ) (i : Bool) (t : ℝ) := 𝒰 l t=0 ∧ sign i*𝒲 l t < R true
theorem classify (t : Pulse l.T g) (hr : t.run) :
    (i=k ∧ Outer l i t.a ∧ Inner l i t.b) ∨ (i≠k ∧ Inner l i t.a ∧ Outer l i t.b) := by
  obtain ⟨ha,hb,hu,hv⟩ := t.ends hr
  have h₁ := pos_of_mul_pos_left (axis_match_side h s ha) hu.le
  have h₂ := neg_of_mul_pos_left (axis_match_side h s hb) hv.le
  by_cases hi : i=k
  · rw [show sign k=sign i by rw [hi]] at h₁ h₂
    have he := congrArg (fun x => x*R true) (sign_sq i)
    exact Or.inl ⟨hi,⟨at_zero ha,by linarith only [h₁,he]⟩,at_zero hb,by linarith only [h₂,he]⟩
  have hj : sign k= -sign i := by cases i <;> cases k <;> simp_all only [sign,Bool.false_eq_true,if_false,if_true,neg_neg,not_true_eq_false]
  rw [hj] at h₁ h₂
  have he := congrArg (fun x => x*R true) (sign_sq i)
  exact Or.inr ⟨hi,⟨at_zero ha,by linarith only [h₁,he]⟩,at_zero hb,by linarith only [h₂,he]⟩
end Detect

end
end Quartic77.Upper
