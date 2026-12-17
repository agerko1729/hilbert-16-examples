import Quartic75.Exterior.EACoords
import Quartic75.Exterior.EAFan
import Quartic75.Flow.LMPhysicalPlane

/-! # Physical energy and location on the two half-annuli -/

namespace Annular75.Physical
open Quartic75 Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {v u y s r : ℝ}

export Cap75.Physical (field_from form form_cont physical_deriv segment_pos)

def base (_j : Bool) := 2*eps*Real.log eps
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

theorem Q_eq (ht : tile j v u) : Chart.Q (point j v u).1 (point j v u).2 = Z j v u := by
  rw [Chart.Q, Coords.Uid, Coords.Wid, Coords.Qid (tile_strip ht)]

theorem K_eq (ht : tile j v u) : Chart.K (point j v u).1 (point j v u).2 = -k j v u := by
  rw [Chart.K, Coords.Uid, Coords.Wid, Coords.Kid (tile_strip ht)]

theorem Kstar_eq (ht : tile j v u) :
    Chart.Kstar (point j v u).1 (point j v u).2 = -K j true v u := by
  rw [Chart.Kstar, Coords.Uid, Coords.Wid, Aux.Kstar, Coords.Kid (tile_strip ht)]
  change -k j v u + eps*_ = -(k j v u - eps*_)
  ring

theorem fstar_eq (ht : tile j v u) :
    Aux.fstar (point j v u).1 (point j v u).2 =
      Real.log (Z j v u) + Real.log (K j true v u)/Chart.m := by
  change Real.log (Chart.Q _ _) + (Data.nu:ℝ)*Real.log |Chart.Kstar _ _| = _
  rw [Q_eq ht, Kstar_eq ht, abs_neg, Real.log_abs]
  simp only [Data.nu, Chart.m, Rat.cast_div, Rat.cast_one]
  ring

def cart (j : Bool) (s r : ℝ) := point j (V s r) (X j true s r)
def location (j : Bool) (s r : ℝ) := Aux.fromPlane (cart j s r)
abbrev On (j : Bool) (s r : ℝ) := tile j (V s r) (X j true s r)

theorem wall_value (j : Bool) (v y : ℝ) :
    Aux.L (point j v (fan true y)).2 =
      sgn j * (Jlog j v (fan true y)*plus true y*minus true y/(plus true y+minus true y)^2) := by
  have hs := (Fan.sum_pos true y).ne'
  have hf : 1-(fan true y)^2 = 4*plus true y*minus true y/(plus true y+minus true y)^2 := by
    unfold fan
    field_simp
    ring
  simp only [Aux.L,point,Jlog,ny,hf]
  change -d + _ + d = _
  ring

theorem wall_sign (ht : On j s r) :
    if j then 0 < Aux.L (cart j s r).2 else Aux.L (cart j s r).2 < 0 := by
  have hJ : 0 < Jlog j (V s r) (fan true (Y s r)) :=
    lt_of_lt_of_le (by norm_num) (Coords.range (b:=true) ht).2.2
  have hp : 0 < plus true (Y s r) := stretch_pos _
  have hn : 0 < minus true (Y s r) := stretch_pos _
  have hx := div_pos (mul_pos (mul_pos hJ hp) hn) (sq_pos_of_pos (add_pos hp hn))
  rw [cart,X,wall_value]
  cases j
  · exact mul_neg_of_neg_of_pos (by norm_num [sgn]) hx
  · exact mul_pos (by norm_num [sgn]) hx

theorem L_ne (ht : On j s r) : Aux.L (cart j s r).2 ≠ 0 := by
  cases j
  · exact ne_of_lt (wall_sign ht)
  · exact ne_of_gt (wall_sign ht)

theorem stretch_deficit (ht : tile j v (fan true y)) :
    deficit j (point j v (fan true y)) = B j true v (fan true y) + depth true y := by
  have hp : plus true y ≠ 0 := (stretch_pos _).ne'
  have hn : minus true y ≠ 0 := (stretch_pos _).ne'
  have hs := (Fan.sum_pos true y).ne'
  have hl := (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100) (Coords.range (b:=true) ht).2.2).ne'
  have hsign (t : ℝ) : Real.log (sgn j*t) = Real.log t := by
    cases j <;> simp [sgn]
  have hP := stretch_eq (1+y)
  have hN := stretch_eq (1-y)
  rw [Center75.eta,Real.log_div (stretch_pos _).ne' eps_pos.ne'] at hP hN
  rw [deficit,fstar_eq ht,Coords.B_eq ht,wall_value,hsign,
    Real.log_div (mul_ne_zero (mul_ne_zero hl hp) hn) (pow_ne_zero _ hs),
    Real.log_mul (mul_ne_zero hl hp) hn,Real.log_mul hl hp,Real.log_pow]
  simp only [base,depth,plus,minus,ep,if_true,Nat.cast_ofNat]
  linarith only [hP,hN]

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
    exact neg_neg_of_pos ((one_div_pos.mpr G_pos).trans_le (Coords.k_lower ht))

theorem location_period (j : Bool) (r : ℝ) :
    location j (2*Real.pi) r = location j 0 r := by simp [location, cart, X, V, Y]

#print axioms energy
#print axioms side

end
end Annular75.Physical
