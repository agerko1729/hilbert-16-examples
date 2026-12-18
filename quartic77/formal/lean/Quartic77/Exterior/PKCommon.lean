import Quartic77.Exterior.PKContact

/- Adapted from Quartic75.Late.LLArcBase, LLArcJet and LLWallSize. -/

/-! # Size of the arc integrand at regular points and at the turn -/
namespace Late77
noncomputable section
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (H H₁ H₂)
set_option autoImplicit false

namespace ArcSize

theorem prod {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h l (abs_nonneg _) ((abs_nonneg _).trans h)

theorem plus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h l)

theorem minus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add h l)

theorem a0_size : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
theorem a1_size : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
theorem a2_size : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
theorem a3_size : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
theorem a4_size : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
theorem a5_size : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size

theorem m_size : |Chart.m| ≤ 3000 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
theorem m1 : |Chart.m-1| ≤ 3000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
theorem m2 : |Chart.m+3/2| ≤ 3000 := by
  rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]

theorem H_size {a b c z : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hz : |z| ≤ 1) :
    |H a b c z| ≤ 54000 := by
  unfold H
  rw [pow_two]
  exact (plus (plus (prod m1 ha) (prod (prod m_size hb) hz))
    (prod (prod m2 hc) (prod hz hz))).trans (by norm_num)

end ArcSize

def corrected (c t : ℝ) := R t - c*(K' t/K t+Chart.m*Q' t/Q t)
end
end Late77

/-! # Local bounds on one-variable derivatives through order two -/
namespace Late77.ArcSize
noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false

structure Step (f : ℝ → ℝ) (l a b : ℝ) : Prop where
  val : |f l| ≤ a
  der : ∃ v, |v| ≤ b ∧ HasDerivAt f v l

variable {f g : ℝ → ℝ} {l a b c d e u x : ℝ}

namespace Step
theorem const (h : |x| ≤ a) : Step (fun _ => x) l a 0 :=
  ⟨h,0,by simp,hasDerivAt_const l x⟩

theorem mono (h : Step f l a b) (ha : a ≤ c) (hb : b ≤ d) : Step f l c d := by
  obtain ⟨v,hv,h'⟩ := h.der
  exact ⟨h.val.trans ha, v, hv.trans hb, h'⟩

theorem first (h : Step f l a b) : |deriv f l| ≤ b := by
  obtain ⟨v,hv,h'⟩ := h.der
  rwa [h'.deriv]

theorem neg (h : Step f l a b) : Step (fun t => -f t) l a b := by
  obtain ⟨v,hv,h'⟩ := h.der
  exact ⟨by rw [abs_neg]; exact h.val, -v,by rwa [abs_neg],h'.neg⟩

theorem add (h : Step f l a b) (k : Step g l c d) :
    Step (fun t => f t+g t) l (a+c) (b+d) := by
  obtain ⟨v,hv,h'⟩ := h.der
  obtain ⟨w,hw,k'⟩ := k.der
  exact ⟨plus h.val k.val,_, plus hv hw,h'.add k'⟩

theorem sub (h : Step f l a b) (k : Step g l c d) :
    Step (fun t => f t-g t) l (a+c) (b+d) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Step f l a b) (k : Step g l c d) :
    Step (fun t => f t*g t) l (a*c) (b*c+a*d) := by
  obtain ⟨v,hv,h'⟩ := h.der
  obtain ⟨w,hw,k'⟩ := k.der
  exact ⟨prod h.val k.val, _, plus (prod hv k.val) (prod h.val hw),h'.mul k'⟩

theorem sq (h : Step f l a b) : Step (fun t => (f t)^2) l (a*a) (b*a+a*b) := by
  simpa only [pow_two] using h.mul h

theorem scale (h : Step f l a b) (hx : |x| ≤ c) : Step (fun t => x*f t) l (c*a) (c*b) := by
  simpa only [zero_mul,zero_add] using (const hx).mul h

theorem inv (h : Step f l a b) (hn : f l ≠ 0) (hi : |(f l)⁻¹| ≤ c) :
    Step (fun t => (f t)⁻¹) l c (b*(c*c)) := by
  obtain ⟨v,hv,h'⟩ := h.der
  refine ⟨hi, _, ?_, h'.inv hn⟩
  rw [div_eq_mul_inv, ←inv_pow,pow_two,neg_mul,abs_neg]
  exact prod hv (prod hi hi)
end Step

structure Jet (f : ℝ → ℝ) (l a b c : ℝ) : Prop where
  val : |f l| ≤ a
  der : ∃ g, Step g l b c ∧ ∀ᶠ t in 𝓝 l, HasDerivAt f (g t) t

namespace Jet

theorem step (h : Jet f l a b c) : Step f l a b := by
  obtain ⟨g,hg,hd⟩ := h.der
  exact ⟨h.val,_,hg.val,hd.self_of_nhds⟩

theorem second (h : Jet f l a b c) : |deriv (deriv f) l| ≤ c := by
  obtain ⟨g,hg,hd⟩ := h.der
  have he : deriv f =ᶠ[𝓝 l] g := hd.mono fun _ ht => ht.deriv
  rw [he.deriv_eq]
  exact hg.first

theorem const (h : |x| ≤ a) : Jet (fun _ => x) l a 0 0 :=
  ⟨h,_,Step.const (by simp : |(0:ℝ)| ≤ 0),Eventually.of_forall fun t => hasDerivAt_const t x⟩

theorem mono (h : Jet f l a b c) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ u) : Jet f l d e u := by
  obtain ⟨g,hg,hd⟩ := h.der
  exact ⟨h.val.trans ha,g,hg.mono hb hc,hd⟩

theorem neg (h : Jet f l a b c) : Jet (fun t => -f t) l a b c := by
  obtain ⟨g,hg,hd⟩ := h.der
  exact ⟨h.step.neg.val,_,hg.neg,hd.mono fun _ ht => ht.neg⟩

theorem add (h : Jet f l a b c) (k : Jet g l d e u) :
    Jet (fun t => f t+g t) l (a+d) (b+e) (c+u) := by
  obtain ⟨v,hv,hd⟩ := h.der
  obtain ⟨w,hw,kd⟩ := k.der
  exact ⟨plus h.val k.val,_,hv.add hw,(hd.and kd).mono fun _ ht => ht.1.add ht.2⟩

theorem sub (h : Jet f l a b c) (k : Jet g l d e u) :
    Jet (fun t => f t-g t) l (a+d) (b+e) (c+u) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Jet f l a b c) (k : Jet g l d e u) :
    Jet (fun t => f t*g t) l (a*d) (b*d+a*e) (c*d+2*b*e+a*u) := by
  obtain ⟨v,hv,hd⟩ := h.der
  obtain ⟨w,hw,kd⟩ := k.der
  have hh := (hv.mul k.step).add (h.step.mul hw)
  exact ⟨prod h.val k.val,_,hh.mono le_rfl (le_of_eq (by ring)),
    (hd.and kd).mono fun _ ht => ht.1.mul ht.2⟩

theorem sq (h : Jet f l a b c) :
    Jet (fun t => (f t)^2) l (a*a) (b*a+a*b) (c*a+2*b*b+a*c) := by
  simpa only [pow_two] using h.mul h

theorem scale (h : Jet f l a b c) (hx : |x| ≤ d) : Jet (fun t => x*f t) l (d*a) (d*b) (d*c) := by
  simpa using (const hx).mul h

theorem inv (h : Jet f l a b c) (hn : f l ≠ 0) (hi : |(f l)⁻¹| ≤ d) :
    Jet (fun t => (f t)⁻¹) l d (b*d^2) (c*d^2+2*b^2*d^3) := by
  obtain ⟨v,hv,hd⟩ := h.der
  have hh := hv.neg.mul (h.step.inv hn hi).sq
  refine ⟨hi,_,hh.mono (le_of_eq (by ring)) (le_of_eq (by ring)),?_⟩
  filter_upwards [hd,hd.self_of_nhds.continuousAt.eventually_ne hn] with t ht hne
  exact (ht.inv hne).congr_deriv (by rw [div_eq_mul_inv,inv_pow])

end Jet
end
end Late77.ArcSize

namespace Late77.WallSize
open Quartic77.Fixed
noncomputable section
theorem invm : |Chart.m⁻¹| ≤ 1/500 := by
  rw [←one_div,abs_of_pos (one_div_pos.mpr Chart.m_pos)]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Chart.m_bounds.1])

set_option maxRecDepth 65536 in
theorem g_size : |(Data.g:ℝ)| ≤ 1 := by
  have h : |Data.g| ≤ 1 := by decide +kernel
  exact_mod_cast h
end
end Late77.WallSize
