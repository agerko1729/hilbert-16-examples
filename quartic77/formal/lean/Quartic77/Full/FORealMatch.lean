import Quartic77.Full.FORealPanel
import Quartic75.Flow.LMPair

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal
open Cap75 (PairBound)
variable {w κ C D : ℝ} {f g f₁ g₁ : ℝ → ℝ}

theorem Size.mono (hf : Size C f w) (hc : C ≤ D) : Size D f w :=
  ⟨hf.val.trans hc,hf.der.trans hc⟩
theorem Close.mono (hf : Close C f g w) (hc : C ≤ D) : Close D f g w :=
  ⟨hf.val.trans hc,hf.der.trans hc⟩
theorem Close.size (hc : Close C f g w) (hf : Size D f w) : Size (C+D) g w := by
  have h₁ := abs_sub_abs_le_abs_sub (g w) (f w)
  have h₂ := abs_sub_abs_le_abs_sub (deriv g w) (deriv f w)
  rw [abs_sub_comm] at h₁ h₂
  exact ⟨by linarith only [h₁,hc.val,hf.val],by linarith only [h₂,hc.der,hf.der]⟩
theorem Close.of_size (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w)
    (h : Size C (fun w => f w-g w) w) : Close C f g w := by
  have he : deriv (fun z => f z-g z) w = deriv f w - deriv g w :=
    (hf.hasDerivAt.sub hg.hasDerivAt).deriv
  exact ⟨h.val,by rw [← he];exact h.der⟩

/-- Comparison of a proposed polynomial and the exact quantity on the same ray.
Both first derivatives are taken with respect to the level parameter w. -/
structure Match (κ C : ℝ) (f g : ℝ → ℝ) (w : ℝ) : Prop where
  nonneg : 0 ≤ κ
  left : DifferentiableAt ℝ f w
  right : DifferentiableAt ℝ g w
  val : PairBound κ C (f w) (g w)
  der : PairBound κ C (deriv f w) (deriv g w)

namespace Match
theorem mono (h : Match κ C f g w) (hc : C ≤ D) : Match κ D f g w :=
  ⟨h.nonneg,h.left,h.right,h.val.mono h.nonneg hc,h.der.mono h.nonneg hc⟩
theorem close (h : Match κ C f g w) : Close (C*κ) f g w := ⟨h.val.close,h.der.close⟩
theorem equal (he : 0 ≤ κ) (hf : DifferentiableAt ℝ f w) (h : Size C f w) : Match κ C f f w :=
  ⟨he,hf,hf,PairBound.equal he h.val,PairBound.equal he h.der⟩
theorem const {a : ℝ} (he : 0 ≤ κ) (ha : |a| ≤ C) : Match κ C (fun _ => a) (fun _ => a) w :=
  equal he (differentiableAt_const a) ⟨ha,by simpa using (abs_nonneg a).trans ha⟩
theorem of_close (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w)
    (h : Size C f w) (he : Close κ f g w) (hk : κ ≤ 1) : Match κ (C+1) f g w := by
  have hn := (abs_nonneg _).trans he.val
  have hv := (abs_nonneg _).trans h.val
  have hl := (he.size h).mono (by linarith only [hk] : κ+C ≤ C+1)
  have hm := he.mono (show κ ≤ (C+1)*κ by linarith only [mul_nonneg hv hn])
  exact ⟨hn,hf,hg,⟨h.val.trans (le_add_of_nonneg_right zero_le_one),hl.val,hm.val⟩,
    ⟨h.der.trans (le_add_of_nonneg_right zero_le_one),hl.der,hm.der⟩⟩

theorem add (h : Match κ C f g w) (l : Match κ D f₁ g₁ w) :
    Match κ (C+D) (fun z => f z+f₁ z) (fun z => g z+g₁ z) w := by
  refine ⟨h.nonneg,h.left.add l.left,h.right.add l.right,h.val.add l.val,?_⟩
  rw [deriv_fun_add h.left l.left,deriv_fun_add h.right l.right]
  exact h.der.add l.der

theorem sub (h : Match κ C f g w) (l : Match κ D f₁ g₁ w) :
    Match κ (C+D) (fun z => f z-f₁ z) (fun z => g z-g₁ z) w := by
  refine ⟨h.nonneg,h.left.sub l.left,h.right.sub l.right,h.val.sub l.val,?_⟩
  rw [deriv_fun_sub h.left l.left,deriv_fun_sub h.right l.right]
  exact h.der.sub l.der

theorem mul (h : Match κ C f g w) (l : Match κ D f₁ g₁ w) :
    Match κ (4*C*D) (fun z => f z*f₁ z) (fun z => g z*g₁ z) w := by
  have hp := h.val.nonneg
  have hq := l.val.nonneg
  refine ⟨h.nonneg,h.left.mul l.left,h.right.mul l.right,
    (h.val.mul l.val).mono h.nonneg (by nlinarith only [mul_nonneg hp hq]),?_⟩
  rw [deriv_fun_mul h.left l.left,deriv_fun_mul h.right l.right]
  exact ((h.der.mul l.val).add (h.val.mul l.der)).mono h.nonneg (by ring_nf; rfl)

theorem sq (h : Match κ C f g w) :
    Match κ (4*C*C) (fun z => Coeff.sq (f z)) (fun z => Coeff.sq (g z)) w := h.mul h

theorem times {x : ℝ} (h : Match κ C f g w) (hx : |x| ≤ D) :
    Match κ (C*D) (fun z => f z*x) (fun z => g z*x) w := by
  have aux {v u : ℝ} (hh : PairBound κ C v u) : PairBound κ (C*D) (v*x) (u*x) := by
    have hm {a b : ℝ} (hb : |a| ≤ b) : |a*x| ≤ b*D := by
      rw [abs_mul]
      exact mul_le_mul hb hx (abs_nonneg _) ((abs_nonneg _).trans hb)
    exact ⟨hm hh.left,hm hh.right,by rw [←sub_mul]; exact (hm hh.close).trans_eq (by ring)⟩
  refine ⟨h.nonneg,h.left.mul_const x,h.right.mul_const x,aux h.val,?_⟩
  rw [(h.left.hasDerivAt.mul_const x).deriv,(h.right.hasDerivAt.mul_const x).deriv]
  exact aux h.der

theorem scale {x : ℝ} (h : Match κ C f g w) (hx : |x| ≤ D) :
    Match κ (D*C) (fun z => x*f z) (fun z => x*g z) w := by
  simpa only [mul_comm] using h.times hx

end Match
end CertReal

end
end Full77
