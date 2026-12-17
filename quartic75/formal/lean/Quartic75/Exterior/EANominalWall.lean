import Quartic75.Exterior.EANominalGraph

/-! # Half-turns and the signs of the four wall contacts -/
namespace Annular75.Nominal.Graph
open Quartic75 Set
open Dyadic.ChordForm (wallU wallW)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h s t : ℝ}

def ray (b : Bool) (s : ℝ) := if b then s else 2*π-s

theorem cos_ray (b : Bool) (s : ℝ) : Real.cos (ray b s) = Real.cos s := by
  cases b
  · simp [ray,Real.cos_sub]
  · rfl

theorem sin_ray (b : Bool) (s : ℝ) : Real.sin (ray b s) = sgn b*Real.sin s := by
  cases b <;> simp [ray,sgn,Real.sin_sub]

variable (G : Graph j h)
def reach (b : Bool) (s : ℝ) := |G.y (ray b s)|

theorem reach_cont (b : Bool) : Continuous (G.reach b) := by
  have ht : Continuous (ray b) := by cases b <;> unfold ray <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  exact (G.y_cont.comp ht).abs

theorem reach_zero (b : Bool) (hs : Real.sin s = 0) : G.reach b s = 0 := by
  rw [reach,y,Y,sin_ray,hs,mul_zero,mul_zero,abs_zero]

theorem reach_mid (b : Bool) : 1 < G.reach b (π/2) :=
  G.huge (by rw [cos_ray,Real.cos_pi_div_two])

private theorem frozen_pos {v : ℝ} (hv : 1 ≤ v) : fan false v = 1 := by
  have hz : minus false v = 0 := by
    rw [minus,stretch_nominal,max_eq_right (sub_nonpos.mpr hv)]
    norm_num
  have hp := Fan.sum_pos false v
  rw [hz,add_zero] at hp
  rw [fan,hz,add_zero,sub_zero,div_self hp.ne']

private theorem frozen_neg {v : ℝ} (hv : v ≤ -1) : fan false v = -1 := by
  have hz : plus false v = 0 := by
    rw [plus,stretch_nominal,max_eq_right (by linarith only [hv])]
    norm_num
  have hp := Fan.sum_pos false v
  rw [hz,zero_add] at hp
  rw [fan,hz,zero_add,zero_sub,neg_div,div_self hp.ne']

theorem freeze {b : Bool} (hs : s ∈ Icc 0 π) (ha : 1 ≤ G.reach b s) :
    G.u (ray b s) = sgn b := by
  have hh : 0 ≤ G.r (ray b s)*Real.sin s :=
    mul_nonneg (G.positive _).le (Real.sin_nonneg_of_mem_Icc hs)
  have he : G.y (ray b s) = sgn b*(G.r (ray b s)*Real.sin s) := by rw [y,Y,sin_ray]; ring
  cases b
  · have hn : G.y (ray false s) ≤ 0 := by rw [he]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [sgn]) hh
    rw [reach,abs_of_nonpos hn] at ha
    exact frozen_neg (by linarith only [ha])
  · have hn : 0 ≤ G.y (ray true s) := by rw [he]; exact mul_nonneg (by norm_num [sgn]) hh
    rw [reach,abs_of_nonneg hn] at ha
    exact frozen_pos ha

theorem on_wall {b : Bool} (hs : s ∈ Icc 0 π) (ha : 1 ≤ G.reach b s) :
    G.t (ray b s) = -d ∧ (if xor j b then 0 < G.x (ray b s) else G.x (ray b s) < 0) := by
  have hf := G.freeze hs ha
  have hl : 0 < lam j (G.v (ray b s)) (G.u (ray b s)) :=
    lt_of_lt_of_le (by norm_num) (Coords.lam_bounds (G.strip _)).1
  change -d + lam j _ _ * ny j _ = -d ∧ _
  have he : G.x (ray b s) = lam j (G.v (ray b s)) (G.u (ray b s)) * nx j (G.u (ray b s)) := rfl
  rw [he,hf] at *
  cases j <;> cases b <;> norm_num [nx,ny,sgn] at hl ⊢ <;> exact hl

theorem wall_axes (hw : G.t s = -d) : G.curve.u s = wallU (G.x s) ∧ G.curve.w s = wallW (G.x s) := by
  change Aux.U (G.x s) (G.t s) = _ ∧ Aux.W (G.x s) (G.t s) = _
  rw [hw]
  exact ⟨rfl,rfl⟩

theorem wall_Q (hw : G.t s = -d) : G.curve.z s = RingChord.Q (G.x s) := by
  change Chart.Q (G.x s) (G.t s) = _
  rw [hw]
  rfl

theorem contact {inner b : Bool} (hs : s ∈ Icc 0 π) (ha : 1 ≤ G.reach b s)
    (he : G.Part inner (ray b s)) : RingChord.Hit inner (xor j b) (-h) (G.x (ray b s)) := by
  obtain ⟨hw,hd⟩ := G.on_wall hs ha
  obtain ⟨hu,hv⟩ := G.wall_axes hw
  have hp := G.curve.pos (ray b s)
  have ht := he.level
  have hh := he.edge
  rw [G.wall_Q hw] at hh
  rw [hu,hv] at hp ht hh
  exact ⟨hd,hp.1,hp.2,ht,hh⟩

theorem inject {b : Bool} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
    (hy : G.reach b s = 1) (hy' : G.reach b t = 1)
    (hx : G.x (ray b s) = G.x (ray b t)) : s = t := by
  have hz : G.curve.z (ray b s) = G.curve.z (ray b t) := by
    rw [G.wall_Q (G.on_wall hs hy.ge).1,G.wall_Q (G.on_wall ht hy'.ge).1,hx]
  rw [G.qeq,G.qeq,G.freeze hs hy.ge,G.freeze ht hy'.ge] at hz
  have hv := (Physical.Z_mono j (sgn b)).injective hz
  have hf (r : ℝ) : (G.v (ray b r)-w0)^2+(G.reach b r)^2 = (G.r (ray b r))^2 := by
    rw [reach,sq_abs]
    unfold v y V Y
    linear_combination (G.r (ray b r))^2 * Real.sin_sq_add_cos_sq (ray b r)
  have he : (G.r (ray b s))^2 = (G.r (ray b t))^2 := by rw [← hf,← hf,hv,hy,hy']
  have hrr : G.r (ray b s) = G.r (ray b t) :=
    by nlinarith only [he,G.positive (ray b s),G.positive (ray b t)]
  unfold v V at hv
  rw [hrr,cos_ray,cos_ray] at hv
  exact Real.strictAntiOn_cos.injOn hs ht
    (mul_left_cancel₀ (G.positive (ray b t)).ne' (sub_right_inj.mp hv))

end
end Annular75.Nominal.Graph

