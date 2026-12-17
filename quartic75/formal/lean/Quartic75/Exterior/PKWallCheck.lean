import Quartic75.Exterior.PKWallApprox
import Quartic75.Exterior.PKPointBase

/-! # The wall panel and the two marker terms -/
namespace PKChord
noncomputable section
open Quartic75 Set WallSize LateChord.ArcSize
open LateChord (B WallPanel)
open WideChord (d)
set_option autoImplicit false
variable {l A left right sr sl c tol jr jl : ℝ} {pw : ℝ → ℝ}

private theorem marker_error (q : Anchor l A left right sr sl tol) (i : Bool)
    {j x₀ y₀ : ℝ} (hx₀ : x₀ ∈ band) (hy₀ : y₀ ∈ Icc (0:ℝ) 1)
    (hx : |x₀-x i l| ≤ 10^4*tol) (hq : |Q x₀-zz (b l) A y₀| ≤ tol)
    (hj : |j-JJ (b l) A y₀| ≤ tau l*tol/2) :
    |j*B x₀-J l (y i l)*B (x i l)| ≤ 10^11*tol := by
  have h := q.good
  have ht := q.tol_pos.le
  have hl := h.y_mem i
  have hQ := Step.dist (convex_Icc _ _) (fun _ ht => (qjet ht).step) hx₀ (h.x_mem i)
  have hB := Step.dist (convex_Icc _ _) (fun _ ht => (Bjet ht).step) hx₀ (h.x_mem i)
  have ha : A ≤ b l := by linarith only [q.low.2,q.turn.1]
  have hm := zz_mem ha hy₀
  have hh : |JJ (b l) A y₀-J l (y i l)| ≤ 2000*|zz (b l) A y₀-z l (y i l)| :=
    power_dist (y:=z l (y i l)) ⟨by linarith only [hm.1,q.low.1],hm.2⟩
      ⟨by linarith only [(h.z_bounds hl).1],(h.z_mem hl).2⟩
  rw [h.marks] at hh
  rw [abs_sub_comm] at hq
  have hu : |j-J l (y i l)| ≤ 10^8*tol := by
    linarith only [hh,hj,hQ,hx,hq,ht,mul_le_mul_of_nonneg_right q.scale.2.le ht,
      abs_sub_le (zz (b l) A y₀) (Q x₀) (Q (x i l)),
      abs_sub_le j (JJ (b l) A y₀) (J l (y i l))]
  have he : |J l (y i l)| ≤ 1 := by rw [abs_of_pos (J_pos _ _)]; exact h.J_le_one hl
  rw [show j*B x₀-J l (y i l)*B (x i l) =
    (j-J l (y i l))*B x₀+J l (y i l)*(B x₀-B (x i l)) by ring]
  exact (plus (prod hu (Bjet hx₀).val) (prod he hB)).trans (by linarith only [hx,ht])

theorem wall_error (q : Anchor l A left right sr sl tol) (p : WallPanel tol left right c pw)
    (hr : |jr-JJ (b l) A sr| ≤ tau l*tol/2) (hl : |jl-JJ (b l) A sl| ≤ tau l*tol/2) :
    |tau l*d left right*(∫ t in (-1:ℝ)..1, pw t) + jr*B right - jl*B left - wall l| ≤
      10^19*tol := by
  have h1 := marker_error q true q.safe_b.1
    ⟨by linarith only [q.lower.1],by linarith only [q.lower.2]⟩ q.r_close q.rq hr
  have h2 := marker_error q false q.safe_a.1
    ⟨by linarith only [q.upper.1],by linarith only [q.upper.2]⟩ q.l_close q.lq hl
  have h3 := wall_model q p
  have h4 := wall_shift q p.magnitude
  unfold wall
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,q.tol_pos]

#print axioms wall_error
end
end PKChord
