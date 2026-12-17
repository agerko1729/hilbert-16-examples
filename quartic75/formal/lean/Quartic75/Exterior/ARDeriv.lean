import Quartic75.Exterior.ARDerivBase
import Quartic75.Exterior.ARRange
import Quartic75.Exterior.ARContact

/-! # Derivatives of the axis integrals throughout the annular band -/
namespace RingChord
open Quartic75 Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem axis_der (inner i : Bool) {F : ℝ} (hf : F ∈ band) :
    HasDerivAt (axisMass inner (fun i f s => P i (Z inner i f s)) i)
      (-(Chart.m*weight F)*axisMass inner (A inner) i F +
        P i (Q (x inner true F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner true) F) -
        P i (Q (x inner false F))*((if i then (Data.c:ℝ) else (Data.e:ℝ))*deriv (x inner false) F)) F := by
  apply axis_has (fun j => hit inner j hf)
  have he : band ∈ 𝓝 F := isOpen_Ioo.mem_nhds hf
  filter_upwards [he] with f h
  exact ⟨fun j => (hit inner j h).smooth,(interval_order inner i h).le,
    fun _ hs => (axis inner i h hs).1⟩

#print axioms axis_der
end
end RingChord
