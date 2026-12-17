import Quartic75.Exterior.EPNominalGraph

/-! # Quadrants of the level arcs and the collapsed part of the lower chart -/
namespace Peak75.Nominal.Graph
open Quartic75 Set
open Dyadic.ChordForm (wallU wallW height)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {h s : ℝ}

theorem first_up (D : Graph true h) (hs : s ∈ Icc 0 π) : D.curve.Part (F0-h) (-1) 1 s := by
  have hu : D.u s ≤ 0 := sub_nonpos.mpr (D.first_y hs)
  exact ⟨D.height_eq (Or.inl rfl),by change -1*|D.u s| = D.u s;rw [abs_of_nonpos hu];ring,D.wsign s⟩

theorem last_up (D : Graph true h) (hs : s ∈ Icc π (2*π)) : D.curve.Part (F0-h) 1 1 s := by
  have hu : 0 ≤ D.u s := sub_nonneg.mpr (D.last_y hs)
  exact ⟨D.height_eq (Or.inl rfl),by change 1*|D.u s| = D.u s;rw [abs_of_nonneg hu,one_mul],D.wsign s⟩

variable (D : Graph false h)

theorem formula (s : ℝ) : D.u s = (D.v s-u0)*((max (D.y s) 0)^3-1) := by
  change (D.v s-u0)*(z false (D.y s)-1) = _
  rw [z,stretch_nominal,stretch_nominal,max_eq_left zero_le_one,one_pow,div_one]

theorem first_down (hs : s ∈ Icc 0 π) : D.curve.Part (F0-h) 1 (-1) s := by
  have hp := D.first_y hs
  have hu : 0 ≤ D.u s := by
    rw [D.formula,max_eq_left (zero_le_one.trans hp)]
    exact mul_nonneg (sub_nonneg.mpr (D.v_gt s).le) (sub_nonneg.mpr (one_le_pow₀ hp))
  exact ⟨D.height_eq (Or.inr (zero_le_one.trans hp)),
    by change 1*|D.u s| = D.u s;rw [abs_of_nonneg hu,one_mul],D.wsign s⟩

private theorem last_bounds (hs : s ∈ Icc π (2*π)) : u0-D.v s ≤ D.u s ∧ D.u s ≤ 0 := by
  have hp : 0 ≤ max (D.y s) 0 := le_max_right _ _
  have hr : max (D.y s) 0 ≤ 1 := max_le (D.last_y hs) zero_le_one
  have ht := sub_nonneg.mpr (D.v_gt s).le
  rw [D.formula]
  exact ⟨by linarith only [mul_nonneg ht (pow_nonneg hp 3)],
    mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (pow_le_one₀ hp hr))⟩

theorem last_down (hs : s ∈ Icc π (2*π)) (hy : 0 ≤ D.y s) : D.curve.Part (F0-h) (-1) (-1) s := by
  have hu := (D.last_bounds hs).2
  exact ⟨D.height_eq (Or.inr hy),by change -1*|D.u s| = D.u s;rw [abs_of_nonpos hu];ring,D.wsign s⟩

theorem u_wall (hy : D.y s ≤ 0) : D.u s = u0-D.v s := by
  rw [D.formula,max_eq_right hy]
  ring

theorem wall (hy : D.y s ≤ 0) : D.u s = wallU (D.x s) ∧ D.w s = wallW (D.x s) := by
  have he := D.u_wall hy
  have hv := (D.tile_at s).1
  have hw : D.w s = -w0 (D.v s) := by
    rw [w,W,Coords.w_unclip (D.tile_at s),he,← Coords.wall_sq,
      Real.sqrt_sq (w0_pos hv.le).le,show sgn false = -1 from rfl,neg_one_mul]
  have hy' : (point false (D.v s) (D.u s)).2 = -d := by
    change -e*D.u s+c*D.w s = -d
    rw [he,hw,w0]
    field_simp [Coords.c_pos.ne']
    ring
  have hu := Coords.Uid false (D.v s) (D.u s)
  have hw := Coords.Wid false (D.v s) (D.u s)
  rw [hy'] at hu hw
  exact ⟨hu.symm,hw.symm⟩

theorem abscissa (hy : D.y s ≤ 0) : c*D.x s + e*d = u0 - D.v s := by
  have he := (D.wall hy).1.symm.trans (D.u_wall hy)
  change c*D.x s-e*(-d) = _ at he
  linarith only [he]

theorem contact (hy : D.y s = 0) : D.x s < 0 ∧
    (0 < Q (D.x s) ∧ Kcut (D.x s) < 0) ∧ Dyadic.Contact.height (D.x s) = F0-h := by
  have hp := D.pos s
  have hf := D.height_eq (Or.inr hy.ge)
  obtain ⟨hu,hw⟩ := D.wall hy.le
  rw [hu,hw] at hp hf
  have hd : 0 < e*d := mul_pos Coords.e_pos (lt_trans (by norm_num) d_bounds.1)
  have hc : c*D.x s < 0 := by linarith only [D.abscissa hy.le,D.v_gt s,hd]
  exact ⟨neg_of_mul_neg_right hc Coords.c_pos.le,hp,hf⟩

def mid := π + π/2

theorem mid_between : π < mid ∧ mid < 2*π := by
  unfold mid
  constructor <;> linarith only [Real.pi_pos]

theorem mid_y (hh : 0 < h) : D.y mid < 0 := by
  by_contra! hy
  have hv : D.v mid = v0 := by
    rw [v,V,mid,Real.cos_add,Real.sin_pi,Real.cos_pi_div_two]
    ring
  have hu := D.last_bounds ⟨mid_between.1.le,mid_between.2.le⟩
  rw [hv] at hu
  have he := D.height_eq (Or.inr hy)
  rw [height,D.qeq,D.keq,Real.log_neg_eq_log,hv,F0] at he
  have hr : (D.u mid)^2 ≤ l^2 := by
    have hl : -l ≤ D.u mid := by unfold l; linarith only [hu.1]
    nlinarith only [hl,hu.2]
  have hk : Z v0 l ≤ Z v0 (D.u mid) := by
    unfold Z
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hr
      (le_trans (by norm_num) pq_bounds.1.le)) _
  linarith only [he,hh,Real.log_le_log (lt_trans (by norm_num) Zref_bounds.1) hk]

end
end Peak75.Nominal.Graph

