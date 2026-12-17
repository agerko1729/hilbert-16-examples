import Quartic75.FieldProjective
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # Vector field in the two auxiliary half-planes -/

namespace Quartic75.Aux
noncomputable section
open Data

/-- Physical coordinates to auxiliary coordinates. -/
def toPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/w.2, 1/w.2 - d)
/-- Auxiliary coordinates to physical coordinates. -/
def fromPlane (w : ℝ × ℝ) : ℝ × ℝ := (w.1/L w.2, 1/L w.2)

theorem L_toPlane (w : ℝ × ℝ) : L (toPlane w).2 = 1/w.2 := by
  simp [L,toPlane]

theorem from_to (w : ℝ × ℝ) (h : w.2 ≠ 0) : fromPlane (toPlane w) = w := by
  ext <;> simp [fromPlane,toPlane,L,h]

theorem to_from (w : ℝ × ℝ) (h : L w.2 ≠ 0) : toPlane (fromPlane w) = w := by
  ext
  · simp [fromPlane,toPlane,h]
  · simp [fromPlane,toPlane,L]

def velocity (w : ℝ × ℝ) : ℝ × ℝ :=
  let x := (toPlane w).1
  let y := (toPlane w).2
  (w.2^2*(-alphaY x y), w.2^2*alphaX x y)

/-- The scalar factor is positive on both half-planes. -/
theorem velocity_kernel (w : ℝ × ℝ) :
    alpha (toPlane w).1 (toPlane w).2 (velocity w).1 (velocity w).2 = 0 := by
  rw [alpha_linear]
  simp only [velocity]
  ring

/-- Pointwise transformation of an arbitrary differentiable solution. -/
theorem trajectory (f : ℝ → ℝ × ℝ) (t : ℝ) (hz : (f t).2 ≠ 0)
    (hf : HasDerivAt f (field (f t)) t) :
    HasDerivAt (fun s => toPlane (f s)) (velocity (f t)) t := by
  have hX : HasDerivAt (fun s => (f s).1) (field (f t)).1 t := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
    exact h
  have hZ : HasDerivAt (fun s => (f s).2) (field (f t)).2 t := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t hf
    exact h
  have h := (hX.div hZ hz).prodMk (((hasDerivAt_const t (1:ℝ)).div hZ hz).sub_const (d:ℝ))
  have he : field (f t) = _ := field_projective (f t).1 (f t).2 hz
  rw [he] at h
  convert h using 1
  ext <;> simp only [velocity,toPlane,L] <;> field_simp <;> ring

end
end Quartic75.Aux
