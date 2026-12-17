import Quartic75.Medium.LNVal
namespace Mid75
noncomputable section
open Filter
open scoped Topology
abbrev FN₁ := Bool → ℝ → ℝ

/-- Estimate values, slopes and their differences at two nearby
points, one in each of the perturbed and nominal charts. -/
structure Twin (e C : ℝ) (f : FN₁) (x y : ℝ) : Prop where
  left : DifferentiableAt ℝ (f true) x
  right : DifferentiableAt ℝ (f false) y
  val : PairBound e C (f true x) (f false y)
  der : PairBound e C (deriv (f true) x) (deriv (f false) y)

namespace Twin
variable {f g : FN₁} {C D e E x y k : ℝ}

theorem of_der {u v : ℝ} (h : HasDerivAt (f true) u x) (l : HasDerivAt (f false) v y)
    (hv : PairBound e C (f true x) (f false y)) (hd : PairBound e C u v) :
    Twin e C f x y :=
  ⟨h.differentiableAt, l.differentiableAt, hv, by rw [h.deriv,l.deriv]; exact hd⟩

theorem mono (h : Twin e C f x y) (he : 0 ≤ e) (hc : C ≤ D) : Twin e D f x y :=
  ⟨h.left, h.right, h.val.mono he hc, h.der.mono he hc⟩
theorem enlarge (h : Twin e C f x y) (he : e ≤ E) : Twin E C f x y :=
  ⟨h.left, h.right, h.val.enlarge he, h.der.enlarge he⟩

theorem constant {q : Bool → ℝ} (he : 0 ≤ e) (h : PairBound e C (q true) (q false)) :
    Twin e C (fun b _ => q b) x y :=
  of_der (hasDerivAt_const _ _) (hasDerivAt_const _ _) h
    (PairBound.equal he (by simpa using h.nonneg))

theorem const {z : ℝ} (he : 0 ≤ e) (h : |z| ≤ C) :
    Twin e C (fun _ _ => z) x y :=
  constant he (PairBound.equal he h)

theorem congr (h : Twin e C f x y) (hl : g true =ᶠ[𝓝 x] f true)
    (hr : g false =ᶠ[𝓝 y] f false) : Twin e C g x y :=
  of_der (h.left.hasDerivAt.congr_of_eventuallyEq hl) (h.right.hasDerivAt.congr_of_eventuallyEq hr)
    (by rw [hl.self_of_nhds,hr.self_of_nhds]; exact h.val) h.der

theorem neg (h : Twin e C f x y) : Twin e C (fun b t => -f b t) x y :=
  of_der h.left.hasDerivAt.neg h.right.hasDerivAt.neg h.val.neg h.der.neg

theorem add (h : Twin e C f x y) (l : Twin e D g x y) :
    Twin e (C+D) (fun b t => f b t + g b t) x y :=
  of_der (h.left.hasDerivAt.add l.left.hasDerivAt) (h.right.hasDerivAt.add l.right.hasDerivAt)
    (h.val.add l.val) (h.der.add l.der)

theorem sub (h : Twin e C f x y) (l : Twin e D g x y) :
    Twin e (C+D) (fun b t => f b t - g b t) x y :=
  of_der (h.left.hasDerivAt.sub l.left.hasDerivAt) (h.right.hasDerivAt.sub l.right.hasDerivAt)
    (h.val.sub l.val) (h.der.sub l.der)

theorem mul (h : Twin e C f x y) (l : Twin e D g x y) (he : 0 ≤ e) :
    Twin e (4*C*D) (fun b t => f b t * g b t) x y := by
  have hc := h.val.nonneg
  have hd := l.val.nonneg
  exact of_der (h.left.hasDerivAt.mul l.left.hasDerivAt) (h.right.hasDerivAt.mul l.right.hasDerivAt)
    ((h.val.mul l.val).mono he (by gcongr; norm_num))
    (((h.der.mul l.val).add (h.val.mul l.der)).mono he (le_of_eq (by ring)))

end Twin
end
end Mid75
