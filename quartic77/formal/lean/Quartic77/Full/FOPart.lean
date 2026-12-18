import Quartic77.Full.FOForm
import Quartic77.Full.FOCart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Calculus for the angular and transverse partial derivatives -/
namespace Full77
noncomputable section
open Quartic77.Fixed Function Set Filter
open scoped Topology
set_option autoImplicit false
variable {t h : ℝ} {f : ℝ → ℝ → ℝ}

theorem part_smooth (i : Bool) (hf : ContDiffAt ℝ 2 (uncurry f) (t,h)) :
    ContDiffAt ℝ 1 (uncurry (part i f)) (t,h) := by
  cases i
  · exact d1_smooth hf
  · exact d2_smooth hf

private def axis (i : Bool) : ℝ×ℝ := if i then (0,1) else (1,0)

private theorem part_eq (i : Bool) (hf : DifferentiableAt ℝ (uncurry f) (t,h)) :
    part i f t h = fderiv ℝ (uncurry f) (t,h) (axis i) := by
  cases i
  · exact d1_eq hf
  · exact d2_eq hf

private theorem part2_eq (i j : Bool) (hf : ContDiffAt ℝ 2 (uncurry f) (t,h)) :
    part i (part j f) t h = fderiv ℝ (fderiv ℝ (uncurry f)) (t,h) (axis i) (axis j) := by
  have he : uncurry (part j f) =ᶠ[𝓝 (t,h)] fun v => fderiv ℝ (uncurry f) v (axis j) := by
    filter_upwards [hf.eventually (by simp)] with v hv
    exact part_eq j (hv.differentiableAt (by norm_num))
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (uncurry f)) (t,h) := hf.fderiv_right (by norm_num)
  rw [part_eq i (part_smooth j hf).differentiableAt_one,he.fderiv_eq,
    fderiv_clm_apply hd.differentiableAt_one (differentiableAt_const _)]
  simp

theorem parts_swap (i j : Bool) (hf : ContDiffAt ℝ 2 (uncurry f) (t,h)) :
    part i (part j f) t h = part j (part i f) t h := by
  rw [part2_eq i j hf,part2_eq j i hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

def tag (i : Bool) : ℝ := if i then 1 else 0
def cut (i : Bool) (t h s : ℝ) := if i then (t,s) else (s,h)
def atV (i : Bool) (t h : ℝ) := if i then h else t
def row (i : Bool) (t h : ℝ) (g : ℝ→ℝ→ℝ) := fun s => g (cut i t h s).1 (cut i t h s).2

@[simp] theorem cut_self (i : Bool) (t h : ℝ) : cut i t h (atV i t h) = (t,h) := by cases i <;> rfl
@[simp] theorem row_self (i : Bool) (t h : ℝ) (g : ℝ→ℝ→ℝ) : row i t h g (atV i t h) = g t h := by
  simp only [row,cut_self]

theorem part_has (i : Bool) (hf : DifferentiableAt ℝ (uncurry f) (t,h)) :
    HasDerivAt (row i t h f) (part i f t h) (atV i t h) := by
  cases i
  · exact d1_has hf
  · exact d2_has hf

theorem via_row (i : Bool) {v : ℝ} (hf : HasDerivAt (row i t h f) v (atV i t h)) :
    part i f t h = v := by cases i <;> exact hf.deriv

namespace Rays.Regular
variable {r : Rays} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem du_has (i : Bool) : HasDerivAt (row i t h r.U) (r.du i t h) (atV i t h) :=
  part_has i ((G.U_smooth t hh).differentiableAt (by norm_num))
theorem dw_has (i : Bool) : HasDerivAt (row i t h r.W) (r.dw i t h) (atV i t h) :=
  part_has i ((G.W_smooth t hh).differentiableAt (by norm_num))
theorem dy_has (i : Bool) : HasDerivAt (row i t h r.y) (r.dy i t h) (atV i t h) :=
  ((G.du_has t hh i).const_mul (-e)).add ((G.dw_has t hh i).const_mul c)
theorem dq_has (i : Bool) : HasDerivAt (row i t h r.Q) (r.dq i t h) (atV i t h) := by
  apply ((((G.du_has t hh i).pow 2).const_sub 1).sub ((G.dw_has t hh i).pow 2)).congr_deriv
  simp only [row_self,dq,Aux.dQ]
  ring
theorem dk_has (i : Bool) : HasDerivAt (row i t h r.K) (r.dk i t h) (atV i t h) := by
  apply (((((G.du_has t hh i).pow 2).const_mul p).const_sub 1).sub
    (((G.dw_has t hh i).pow 2).const_mul q)).congr_deriv
  simp only [row_self,dk,Aux.dK,p,q]
  ring

theorem height_dir (i : Bool) : r.dq i t h / r.Q t h + r.dk i t h / r.K t h / Chart.m = tag i := by
  have hd := ((G.dq_has t hh i).log (by rw [row_self]; exact (G.Q_pos t hh).ne')).add
    (((G.dk_has t hh i).log (by rw [row_self]; exact (G.K_pos t hh).ne')).div_const Chart.m)
  have hv : HasDerivAt (fun s => Chart.T+(cut i t h s).2) (tag i) (atV i t h) := by
    cases i
    · exact hasDerivAt_const t (Chart.T+h)
    · exact (hasDerivAt_id' h).const_add _
  have he : ∀ᶠ s in 𝓝 (atV i t h), (cut i t h s).2 ∈ band := by
    cases i
    · exact Eventually.of_forall (fun _ => hh)
    · exact isOpen_Ioo.mem_nhds hh
  have hd' := hd.congr_of_eventuallyEq (f₁:=fun s => Chart.T+(cut i t h s).2)
    (he.mono (fun s hs => (G.height (cut i t h s).1 hs).symm))
  simpa only [row_self] using hd'.unique hv

end Rays.Regular
end
end Full77
