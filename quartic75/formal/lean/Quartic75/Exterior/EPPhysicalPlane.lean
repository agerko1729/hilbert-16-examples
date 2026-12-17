import Quartic75.Exterior.EPCoords
import Quartic75.Flow.LMPhysicalPlane

/-! # Physical energy and location on the two peak sheets -/

namespace Peak75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {v u y s r : ℝ}

export Cap75.Physical (field_from form form_cont physical_deriv segment_pos)

def base (j : Bool) := F0 + (if j then 0 else eps*Real.log eps)
def deficit (j : Bool) (x : Plane) :=
  base j - (Aux.fstar x.1 x.2 + eps*Real.log (Aux.L x.2))

theorem deficit_energy (j : Bool) (x : Plane) (hl : Aux.L x.2 ≠ 0) :
    deficit j x = base j - Chart.energy (Aux.fromPlane x) := by
  rw [Chart.energy, Aux.energy, Aux.to_from _ hl, Real.log_abs]
  rfl

theorem deficit_form {x : ℝ → Plane} {d : ℝ} {w : Plane}
    (hx : HasDerivAt x w s) (he : HasDerivAt (fun t => deficit j (x t)) d s)
    (hl : Aux.L (x s).2 ≠ 0)
    (hq : Chart.Q (x s).1 (x s).2 ≠ 0) (hk : Chart.Kstar (x s).1 (x s).2 ≠ 0)
    (ht : Aux.thetaDen (x s).1 (x s).2 ≠ 0) :
    form (x s) w = -Aux.thetaDen (x s).1 (x s).2 *
      (d + sigma * Aux.theta (x s).1 (x s).2 w.1 w.2) := by
  have h1 : HasDerivAt (fun t => (x t).1) w.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x s)).comp_hasDerivAt s hx
  have h2 : HasDerivAt (fun t => (x t).2) w.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x s)).comp_hasDerivAt s hx
  have hL : HasDerivAt (fun t => Aux.L (x t).2) w.2 s := h2.add_const _
  have hf := (Aux.fstar_derivative h1 h2 hq hk).add ((hL.log hl).const_mul eps)
  have h := he.unique (hf.const_sub (base j))
  rw [form, Cap75.alpha_eq _ _ _ _ hq hk ht, h]
  change _ * (_ + eps * _ - sigma * _) = _
  ring

theorem Q_eq (ht : tile j v u) : Chart.Q (point j v u).1 (point j v u).2 = Z v u := by
  rw [Chart.Q, Coords.Uid, Coords.Wid, Coords.Qid ht]

theorem K_eq (ht : tile j v u) : Chart.K (point j v u).1 (point j v u).2 = -k v := by
  rw [Chart.K, Coords.Uid, Coords.Wid, Coords.Kid ht]

theorem Kstar_eq (ht : tile j v u) :
    Chart.Kstar (point j v u).1 (point j v u).2 = -K j true v u := by
  rw [Chart.Kstar, Coords.Uid, Coords.Wid, Aux.Kstar, Coords.Kid ht]
  change -k v + eps*_ = -(k v - eps*_)
  ring

theorem fstar_eq (ht : tile j v u) :
    Aux.fstar (point j v u).1 (point j v u).2 =
      Real.log (Z v u) + Real.log (K j true v u)/Chart.m := by
  change Real.log (Chart.Q _ _) + (Data.nu:ℝ)*Real.log |Chart.Kstar _ _| = _
  rw [Q_eq ht, Kstar_eq ht, abs_neg, Real.log_abs]
  simp only [Data.nu, Chart.m, Rat.cast_div, Rat.cast_one]
  ring

theorem wall_stretch (ht : tile false v (U false true v y)) :
    -wall false v (U false true v y) = Jlog false true v (U false true v y) * stretch true y := by
  rw [Coords.wall_lower ht]
  simp only [Jlog,U,z,Bool.false_eq_true,if_false]
  ring

def cart (j : Bool) (s r : ℝ) := point j (V s r) (X j true s r)
def location (j : Bool) (s r : ℝ) := Aux.fromPlane (cart j s r)
abbrev On (j : Bool) (s r : ℝ) := tile j (V s r) (X j true s r)

theorem wall_sign (ht : On j s r) :
    if j then 0 < Aux.L (cart j s r).2 else Aux.L (cart j s r).2 < 0 := by
  cases j
  · change wall false (V s r) (U false true (V s r) (Y s r)) < 0
    have h := mul_pos (lt_of_lt_of_le (by norm_num) (Coords.J_lower (b:=true) ht))
      (stretch_pos (Y s r))
    rw [X, ← wall_stretch ht] at h
    exact neg_pos.mp h
  · exact lt_of_lt_of_le (by norm_num) (Coords.wall_upper ht)

theorem L_ne (ht : On j s r) : Aux.L (cart j s r).2 ≠ 0 := by
  cases j
  · exact ne_of_lt (wall_sign ht)
  · exact ne_of_gt (wall_sign ht)

theorem stretch_deficit (ht : tile j v (U j true v y)) :
    deficit j (point j v (U j true v y)) =
      B j true v (U j true v y) + depth j true y := by
  rw [deficit,fstar_eq ht,Coords.B_eq ht]
  change base j - (_ + eps*Real.log (wall j v (U j true v y))) = _
  cases j
  · have hl := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10^5) (Coords.J_lower (b:=true) ht)).ne'
    have he := stretch_eq y
    rw [Center75.eta, Real.log_div (stretch_pos _).ne' eps_pos.ne'] at he
    rw [← Real.log_neg_eq_log (wall false v _), wall_stretch ht,
      Real.log_mul hl (stretch_pos _).ne']
    simp only [base,depth,Bool.false_eq_true,if_false,ep,if_true]
    linarith only [he]
  · simp only [base,depth,ep,Jlog,if_true,add_zero]
    ring

theorem deficit_eq (ht : On j s r) : deficit j (cart j s r) = A j true s r :=
  stretch_deficit ht

theorem energy (ht : On j s r) : Chart.energy (location j s r) = base j - A j true s r := by
  have he := deficit_energy j (cart j s r) (L_ne ht)
  rw [deficit_eq ht] at he
  unfold location
  linarith only [he]

theorem side (ht : On j s r) :
    (if j then 0 < (location j s r).2 else (location j s r).2 < 0) ∧
      Chart.ellipse (location j s r) < 0 := by
  constructor
  · cases j
    · exact one_div_neg.mpr (wall_sign ht)
    · exact one_div_pos.mpr (wall_sign ht)
  · change Chart.K (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2 < 0
    rw [location, Aux.to_from _ (L_ne ht), cart, K_eq ht]
    exact neg_neg_of_pos ((one_div_pos.mpr G_pos).trans_le ht.2.1)

theorem sheet (ht : On j s r) :
    let p := location j s r
    if j then 0 < Aux.W (Chart.X p) (Chart.Y p) else Aux.W (Chart.X p) (Chart.Y p) < 0 := by
  have he : Aux.W (Chart.X (location j s r)) (Chart.Y (location j s r)) =
      W j (V s r) (X j true s r) := by
    change Aux.W (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2 = _
    rw [location, Aux.to_from _ (L_ne ht), cart, Coords.Wid]
  dsimp only
  rw [he]
  cases j <;> simpa [W,sgn] using Coords.w_pos (V s r) _

theorem location_period (j : Bool) (r : ℝ) :
    location j (2*Real.pi) r = location j 0 r := by simp [location, cart, X, V, Y]

#print axioms energy
#print axioms side

end
end Peak75.Physical
