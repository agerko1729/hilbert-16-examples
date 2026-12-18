import Quartic77.Upper.Chord.ArcPoint

/-! # The mass contributed by an approximate contour panel -/
namespace Low77.Arc
open Set Turn Quartic77.Fixed
noncomputable section

def primitive (i : Bool) (F t : ℝ) := ∫ s in 0..t, A i F s

structure Path where
  z : ℝ → ℝ
  p : ℝ → ℝ
  coord : Bool → ℝ → ℝ
  prim : Bool → ℝ → ℝ

def Path.density (w : Path) (i : Bool) := deriv (w.prim i)
def Path.speed (w : Path) (i : Bool) := deriv (w.coord i)
def Path.change (w : Path) (i : Bool) := w.prim i 1-w.prim i (-1)

structure Panel (r : Bool) (w : Path) (g : ℕ) (e : ℝ) : Prop where
  transport : Transport w.z w.p g e
  zlo : ∀ t ∈ unit, minZ r ≤ w.z t
  zhi : ∀ t ∈ unit, w.z t ≤ 3/2
  p_size : ∀ t ∈ unit, |w.p t| ≤ 2
  coord_diff : ∀ i t, t ∈ unit → DifferentiableAt ℝ (w.coord i) t
  prim_diff : ∀ i t, t ∈ unit → DifferentiableAt ℝ (w.prim i) t
  speed : ∀ i t, t ∈ unit → |w.speed i t| ≤ 2
  density : ∀ i t, t ∈ unit → |w.density i t| ≤ maxI r
  conic : ∀ i t, t ∈ unit → |C i*w.z t-w.p t-(C i-1+d i*(w.coord i t)^2)| ≤ e
  residual : ∀ i t, t ∈ unit →
    |den i (w.z t) (w.p t)*w.density i t-H i (w.z t)*w.speed i t| ≤ 10^6*e

variable {r : Bool} {w : Path} {g : ℕ} {e a b t F : ℝ}

theorem Panel.der_error (h : Panel r w g e) (hf : Good F)
    (hi : |w.p (-1)-kAt F (w.z (-1))| ≤ a) (hu : (a+50*e)*2^g+e ≤ b)
    (hl : b ≤ 1/100) (i : Bool) (ht : t ∈ unit) :
    |A i F (w.coord i t)*w.speed i t-w.density i t| ≤ slopeFac r*b := by
  have hs := h.transport.propagate hf hi ht
  have he : e ≤ b := by linarith only [hs,hu,abs_nonneg (w.p t-kAt F (w.z t))]
  have hz := h.transport.zlo t ht
  have hc := conic_tube hf i (by linarith only [hz]) hs (h.conic i t ht)
  exact integrand i r ⟨h.zlo _ ht,h.zhi _ ht⟩ (h.p_size _ ht) hl (h.speed i _ ht) (h.density i _ ht)
    ⟨by linarith only [hu,hc.1],by linarith only [hu,hc.2]⟩ ((h.residual i _ ht).trans (mul_le_mul_of_nonneg_left he (by norm_num)))

theorem Panel.error (h : Panel r w g e) (hf : Good F)
    (hi : |w.p (-1)-kAt F (w.z (-1))| ≤ a) (hu : (a+50*e)*2^g+e ≤ b)
    (hl : b ≤ 1/100) (i : Bool) :
    |primitive i F (w.coord i 1)-primitive i F (w.coord i (-1))-w.change i| ≤ 2*slopeFac r*b := by
  let f := fun t => primitive i F (w.coord i t)-w.prim i t
  let s := fun t => A i F (w.coord i t)*w.speed i t-w.density i t
  have hd (t : ℝ) (ht : t ∈ unit) : HasDerivWithinAt f (s t) unit t :=
    (((integral_der (As_cont i F) (w.coord i t)).comp t (h.coord_diff i t ht).hasDerivAt).sub
      (h.prim_diff i t ht).hasDerivAt).hasDerivWithinAt
  have he (t : ℝ) (ht : t ∈ unit) : ‖s t‖ ≤ slopeFac r*b := h.der_error hf hi hu hl i ht
  have hs := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd he
    (show (-1:ℝ) ∈ unit from ⟨le_rfl,by norm_num⟩)
    (show (1:ℝ) ∈ unit from ⟨by norm_num,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,show |(1:ℝ)- -1|=2 by norm_num] at hs
  convert hs using 1
  · congr 1;unfold f Path.change;ring
  · ring

end
end Low77.Arc
