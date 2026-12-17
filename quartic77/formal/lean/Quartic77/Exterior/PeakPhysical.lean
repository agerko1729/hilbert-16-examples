import Quartic77.Exterior.PeakTile
import Quartic77.Flow.PhysicalPlane
import Quartic77.Exterior.PeakBasis
import Quartic77.Exterior.PeakScalar
import Quartic77.Exterior.PeakCompare

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPPhysicalPlane, EPPhysicalPolar, EPPhysicalSection, EPPhysicalSpeed, EPPhysicalOrbit, EPPhysical. -/

/-! # Physical energy and location on the two peak sheets -/

namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {v u y s r : ℝ}

export Cap77.Physical (field_from form form_cont physical_deriv segment_pos)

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
  rw [form, Cap77.alpha_eq _ _ _ _ hq hk ht, h]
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
    rw [Center77.eta, Real.log_div (stretch_pos _).ne' eps_pos.ne'] at he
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
    if j then 0 < Aux.W (Aux.toPlane p).1 (Aux.toPlane p).2 else Aux.W (Aux.toPlane p).1 (Aux.toPlane p).2 < 0 := by
  have he : Aux.W (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2 =
      W j (V s r) (X j true s r) := by
    change Aux.W (Aux.toPlane (location j s r)).1 (Aux.toPlane (location j s r)).2 = _
    rw [location, Aux.to_from _ (L_ne ht), cart, Coords.Wid]
  dsimp only
  rw [he]
  cases j <;> simpa [W,sgn] using Coords.w_pos (V s r) _

theorem location_period (j : Bool) (r : ℝ) :
    location j (2*Real.pi) r = location j 0 r := by simp [location, cart, X, V, Y]

end
end Peak77.Physical

/-! # Both charts preserve orientation in the auxiliary plane -/
namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

def push (j : Bool) (v u α β : ℝ) : Plane :=
  let w' := Wv j v u*α + Wu j v u*β
  (c*β + e*w', -e*β + c*w')

def radial (j : Bool) (s r : ℝ) :=
  push j (V s r) (X j true s r) (Real.cos s) (Xr j true s r)
def tangent (j : Bool) (s r b : ℝ) :=
  push j (V s r) (X j true s r) (-r*Real.sin s+Real.cos s*b)
    (Xs j true s r+Xr j true s r*b)
def det (j : Bool) (s r : ℝ) :=
  -(Wv j (V s r) (X j true s r) * Uy j true (V s r) (Y s r))*r
def speed (j : Bool) (s r : ℝ) :=
  Aux.L (cart j s r).2 ^ 2 * det j s r / form (cart j s r) (radial j s r)

theorem push_D {v u : ℝ → ℝ} {t α β : ℝ} (ht : tile j (v t) (u t))
    (hv : HasDerivAt v α t) (hu : HasDerivAt u β t) :
    HasDerivAt (fun z => point j (v z) (u z)) (push j (v t) (u t) α β) t := by
  have hw := along ((Coords.W_smooth ht).differentiableAt (by norm_num)) hv hu
  exact ((hu.const_mul c).add (hw.const_mul e)).prodMk
    ((hu.const_mul (-e)).add (hw.const_mul c))

theorem radial_D (ht : On j s r) : HasDerivAt (cart j s) (radial j s r) r :=
  push_D ht (Polar.Vr s r) (Polar.Xr_der j true s r)

theorem tangent_D {u : ℝ → ℝ} {b : ℝ} (ht : On j s (u s)) (hu : HasDerivAt u b s) :
    HasDerivAt (fun z => cart j z (u z)) (tangent j s (u s) b) s := by
  have hv : HasDerivAt (fun z => V z (u z)) (-u s*Real.sin s+Real.cos s*b) s := by
    apply ((hu.mul (Real.hasDerivAt_cos s)).const_add v0).congr_deriv
    ring
  have hy : HasDerivAt (fun z => Y z (u z)) (u s*Real.cos s+Real.sin s*b) s := by
    apply ((hu.mul (Real.hasDerivAt_sin s)).const_add 1).congr_deriv
    ring
  have hx : HasDerivAt (fun z => X j true z (u z)) (Xs j true s (u s)+Xr j true s (u s)*b) s := by
    apply (Polar.U_der j true hv hy).congr_deriv
    unfold Xs Xr
    ring
  exact push_D ht hv hx

theorem push_wedge (j : Bool) (v u α β γ δ : ℝ) :
    wedge (push j v u α β) (push j v u γ δ) = -Wv j v u*(α*δ-β*γ) := by
  have he : c^2+e^2=1 := Chart.unit_rotation
  dsimp only [push,wedge]
  linear_combination -Wv j v u*(α*δ-β*γ)*he

theorem det_eq (j : Bool) (s r b : ℝ) :
    wedge (radial j s r) (tangent j s r b) = det j s r := by
  rw [radial,tangent,push_wedge]
  unfold Xs Xr det
  linear_combination
    -Wv j (V s r) (X j true s r)*Uy j true (V s r) (Y s r)*r * Real.sin_sq_add_cos_sq s

theorem Wv_sign {v u : ℝ} (ht : tile j v u) :
    if j then 0 < Wv j v u else Wv j v u < 0 := by
  have hv : 0 < v := lt_trans (by linarith only [vmin_bounds.1]) ht.1
  rw [Wv, Coords.Wv ht]
  have hn := mul_pos Coords.a_pos hv
  have hd := mul_pos Coords.q_pos (Coords.w_pos v u)
  cases j
  · simp only [Bool.false_eq_true,if_false,W,sgn,neg_one_mul,mul_neg]
    exact div_neg_of_pos_of_neg hn (neg_neg_of_pos hd)
  · simp only [if_true,W,sgn,one_mul]
    exact div_pos hn hd

theorem Wv_ne {v u : ℝ} (ht : tile j v u) : Wv j v u ≠ 0 := by
  cases j
  · exact ne_of_lt (Wv_sign ht)
  · exact ne_of_gt (Wv_sign ht)

theorem det_pos (ht : On j s r) (hr : 0 < r) : 0 < det j s r := by
  apply mul_pos _ hr
  apply neg_pos.mpr
  cases j
  · have h : 0 < V s r-u0 := lt_of_lt_of_le (by norm_num) (Coords.v_gap ht.1.le)
    exact mul_neg_of_neg_of_pos (Wv_sign ht)
      (mul_pos h (div_pos (stretch_deriv_pos _) (stretch_pos 1)))
  · exact mul_neg_of_pos_of_neg (Wv_sign ht) (by norm_num [Uy])

theorem speed_pos (ht : On j s r) (hr : 0 < r) (hf : 0 < form (cart j s r) (radial j s r)) :
    0 < speed j s r :=
  div_pos (mul_pos (sq_pos_of_ne_zero (L_ne ht)) (det_pos ht hr)) hf

theorem location_D {u : ℝ → ℝ} {b : ℝ} (ht : On j s (u s)) (hu : HasDerivAt u b s)
    (hr : 0 < form (cart j s (u s)) (radial j s (u s)))
    (hz : form (cart j s (u s)) (tangent j s (u s) b) = 0) :
    HasDerivAt (fun z => location j z (u z))
      (speed j s (u s) • field (location j s (u s))) s := by
  have hp := physical_deriv (tangent_D ht hu) (L_ne ht) hr.ne' hz
  rw [det_eq] at hp
  exact hp

theorem push_theta (j : Bool) (v u α β : ℝ) :
    Aux.theta (point j v u).1 (point j v u).2 (push j v u α β).1 (push j v u α β).2 =
      P j true v u*α + T j true v u*β := by
  have hx : (push j v u α β).1 = α*(e*Wv j v u)+β*(c+e*Wu j v u) := by dsimp [push]; ring
  have hy : (push j v u α β).2 = α*(c*Wv j v u)+β*(-e+c*Wu j v u) := by dsimp [push]; ring
  rw [hx,hy,Cap77.theta_linear]
  change α*P j true v u + β*T j true v u = _
  ring

theorem radial_theta (j : Bool) (s r : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (radial j s r).1 (radial j s r).2 =
      rad j true s r := push_theta _ _ _ _ _

theorem tangent_theta (j : Bool) (s r b : ℝ) :
    Aux.theta (cart j s r).1 (cart j s r).2 (tangent j s r b).1 (tangent j s r b).2 =
      rad j true s r*b + ang j true s r := by
  rw [cart,tangent,push_theta]
  unfold rad ang
  ring

end
end Peak77.Physical

/-! # The outer half of the section on the line U = 0 -/
namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

theorem X_zero (j : Bool) (r : ℝ) : X j true 0 r = 0 := by
  cases j <;> simp [X,U,Y,z,(stretch_pos 1).ne']

theorem Xr_zero (j : Bool) (r : ℝ) : Xr j true 0 r = 0 := by
  cases j <;> simp [Xr,Uv,Y,z,(stretch_pos 1).ne']

theorem radial_zero (j : Bool) (r : ℝ) :
    radial j 0 r = (e*Wv j (V 0 r) 0, c*Wv j (V 0 r) 0) := by
  simp only [radial,push,Real.cos_zero,X_zero,Xr_zero,mul_zero,mul_one,add_zero,zero_add]

def sectionZ (j : Bool) (r : ℝ) := 1/Aux.L (cart j 0 r).2
def direction : Plane := (-e*d/c,1)
def lineFor (j : Bool) (r : ℝ → ℝ) : Line := ⟨(e/c,0),direction,sectionZ j ∘ r⟩

theorem sectionZ_smooth (ht : On j 0 r) : ContDiffAt ℝ 1 (sectionZ j) r := by
  have hc : ContDiffAt ℝ 1 (fun t : ℝ => (V 0 t,X j true 0 t)) r := by
    simp only [X_zero,V]
    fun_prop
  have hw := ((Coords.W_smooth ht).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp r hc
  have hd : ContDiffAt ℝ 1 (fun t => Aux.L (cart j 0 t).2) r :=
    ((contDiffAt_const.mul hc.snd).add (contDiffAt_const.mul hw)).add contDiffAt_const
  exact contDiffAt_const.div hd (L_ne ht)

theorem sectionZ_regular (ht : On j 0 r) : deriv (sectionZ j) r ≠ 0 := by
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := cart j 0 r)).comp_hasDerivAt r (radial_D ht)
  have hl : HasDerivAt (fun t => Aux.L (cart j 0 t).2) (radial j 0 r).2 r := hy.add_const _
  have hd : HasDerivAt (sectionZ j) (-(radial j 0 r).2/(Aux.L (cart j 0 r).2)^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div hl (L_ne ht)).congr_deriv
    simp
  have hv := Wv_ne ht
  rw [X_zero] at hv
  rw [hd.deriv,radial_zero]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero Coords.c_pos.ne' hv)) (pow_ne_zero _ (L_ne ht))

theorem zero_line (j : Bool) (r : ℝ) :
    c*(cart j 0 r).1 = e*(Aux.L (cart j 0 r).2-d) := by
  simp only [cart,X_zero,point,mul_zero,zero_add,Aux.L]
  change c*(e*_) = e*(c*_+d-d)
  ring

theorem mark {f : ℝ → ℝ} {x : ℝ} (ht : On j 0 (f x)) :
    (lineFor j f).mark x = location j 0 (f x) := by
  have hc := Coords.c_pos.ne'
  have hl := L_ne ht
  ext
  · change e/c + 1/Aux.L (cart j 0 (f x)).2 * (-e*d/c) =
      (cart j 0 (f x)).1 / Aux.L (cart j 0 (f x)).2
    field_simp
    linarith only [zero_line j (f x)]
  · change 0 + sectionZ j (f x) * 1 = sectionZ j (f x)
    ring

theorem X_zero_iff (ht : On j s r) : X j true s r = 0 ↔ Y s r = 1 := by
  cases j
  · have hv : 0 < V s r-u0 := lt_of_lt_of_le (by norm_num) (Coords.v_gap ht.1.le)
    change (V s r-u0)*(stretch true (Y s r)/stretch true 1-1) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right hv.ne',sub_eq_zero,div_eq_iff (stretch_pos 1).ne',one_mul]
    exact stretch_mono.injective.eq_iff
  · change 1 - Y s r = 0 ↔ _
    rw [sub_eq_zero,eq_comm]

theorem recover {θ t : ℝ} (hr : On j s r) (ht : On j θ t)
    (he : location j s r = location j θ t) :
    V s r = V θ t ∧ X j true s r = X j true θ t := by
  have hc := congrArg Aux.toPlane he
  simp only [location,Aux.to_from _ (L_ne hr),Aux.to_from _ (L_ne ht)] at hc
  have hu := congrArg (fun p : Plane => Aux.U p.1 p.2) hc
  have hk := congrArg (fun p : Plane => Chart.K p.1 p.2) hc
  simp only [cart,Coords.Uid] at hu
  simp only [cart,K_eq hr,K_eq ht,neg_inj,k,sub_left_inj] at hk
  have hd := mul_left_cancel₀ Coords.a_pos.ne' hk
  refine ⟨?_,hu⟩
  nlinarith only [hd,hr.1,ht.1,vmin_bounds.1]

theorem avoids {t : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : On j s r) (ht : On j 0 t)
    (hrp : 0 < r) (htp : 0 < t) : location j s r ≠ location j 0 t := by
  intro he
  obtain ⟨hv,hx⟩ := recover hr ht he
  rw [X_zero,X_zero_iff hr,Y] at hx
  have hz : r*Real.sin s = 0 := by linarith only [hx]
  have hs' := (mul_eq_zero.mp hz).resolve_left hrp.ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with h | h | h
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 h).ne' hs').elim
    · exact h
    · have hl := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.2])
      rw [Real.sin_sub_pi, hs', neg_zero] at hl
      exact (lt_irrefl _ hl).elim
  simp only [V,hp,Real.cos_zero,Real.cos_pi,mul_neg_one,mul_one] at hv
  linarith only [hv,hrp,htp]

theorem transverse (ht : On j 0 r) (hf : 0 < form (cart j 0 r) (radial j 0 r)) :
    wedge (field (location j 0 r)) direction ≠ 0 := by
  let x := (cart j 0 r).1
  let y := (cart j 0 r).2
  have hz : e*Aux.alphaX x y + c*Aux.alphaY x y ≠ 0 := by
    rw [form,Aux.alpha_linear,radial_zero] at hf
    have he : 0 < Wv j (V 0 r) 0*(e*Aux.alphaX x y + c*Aux.alphaY x y) := by
      dsimp only [x,y]
      linarith only [hf]
    exact right_ne_zero_of_mul he.ne'
  have hl : Aux.L y ≠ 0 := L_ne ht
  have hc := Coords.c_pos.ne'
  have he : wedge (field (location j 0 r)) direction =
      -(1/Aux.L y)^4 * (Aux.L y/c) * (e*Aux.alphaX x y+c*Aux.alphaY x y) := by
    rw [location,field_from _ hl]
    dsimp only [wedge,direction]
    change (1/Aux.L y)^4*(-x*Aux.alphaX x y-Aux.L y*Aux.alphaY x y)*1 -
      (1/Aux.L y)^4*(-Aux.alphaX x y)*(-e*d/c) = _
    have h : c*x = e*(Aux.L y-d) := zero_line j r
    field_simp
    linear_combination -Aux.alphaX x y*h
  rw [he]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (one_div_ne_zero hl)))
    (div_ne_zero hl hc)) hz

end
end Peak77.Physical

/-! # Continuity of the change of time -/
namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ} {u : ℝ → ℝ}

private theorem X_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => X j true z (u z)) s :=
  (Polar.X_smooth j true).continuous.continuousAt.comp_of_eq (continuousAt_id.prodMk hu) rfl

private theorem comp_three {f : ℝ → ℝ → ℝ} {v x : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (v s,x s))
    (hv : ContinuousAt v s) (hx : ContinuousAt x s) :
    ContinuousAt (fun z => f (v z) (x z)) s ∧
    ContinuousAt (fun z => d1 f (v z) (x z)) s ∧
    ContinuousAt (fun z => d2 f (v z) (x z)) s := by
  have h := hv.prodMk hx
  exact ⟨hf.continuousAt.comp_of_eq h rfl, (d1_smooth hf).continuousAt.comp_of_eq h rfl,
    (d2_smooth hf).continuousAt.comp_of_eq h rfl⟩

private theorem W_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => W j (V z (u z)) (X j true z (u z))) s ∧
    ContinuousAt (fun z => Wv j (V z (u z)) (X j true z (u z))) s ∧
    ContinuousAt (fun z => Wu j (V z (u z)) (X j true z (u z))) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  unfold Wv Wu
  exact comp_three (v:=fun z => V z (u z)) (x:=fun z => X j true z (u z))
    (Coords.W_smooth ht) hv (X_cont j hu)

private theorem Uy_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun z => Uy j true (V z (u z)) (Y z (u z))) s := by
  have hv : ContinuousAt (fun z => V z (u z)) s := by unfold V; fun_prop
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hS' := (stretch_smooth true).continuous_deriv (by norm_num)
  cases j
  · exact (hv.sub continuousAt_const).mul ((hS'.continuousAt.comp hy).div_const _)
  · exact continuousAt_const

private theorem Uv_cont (j : Bool) (hu : ContinuousAt u s) :
    ContinuousAt (fun t => Uv j true (Y t (u t))) s := by
  have hy : ContinuousAt (fun z => Y z (u z)) s := by unfold Y; fun_prop
  have hS := (stretch_smooth true).continuous
  cases j
  · exact ((hS.continuousAt.comp hy).div_const _).sub continuousAt_const
  · exact continuousAt_const

private theorem cart_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => cart j z (u z)) s := by
  have hx := X_cont j hu
  have hw := (W_cont hu ht).1
  exact ((hx.const_mul c).add (hw.const_mul e)).prodMk ((hx.const_mul (-e)).add (hw.const_mul c))

private theorem radial_cont (hu : ContinuousAt u s) (ht : On j s (u s)) :
    ContinuousAt (fun z => radial j z (u z)) s := by
  have hV := Uv_cont j hu
  have hU := Uy_cont j hu
  obtain ⟨h1,h2⟩ := (W_cont hu ht).2
  have hb : ContinuousAt (fun z => Xr j true z (u z)) s :=
    (hV.mul Real.continuous_cos.continuousAt).add (hU.mul Real.continuous_sin.continuousAt)
  have hh := (h1.mul Real.continuous_cos.continuousAt).add (h2.mul hb)
  exact ((hb.const_mul c).add (hh.const_mul e)).prodMk ((hb.const_mul (-e)).add (hh.const_mul c))

theorem speed_cont (hu : ContinuousAt u s) (ht : On j s (u s))
    (hf : form (cart j s (u s)) (radial j s (u s)) ≠ 0) :
    ContinuousAt (fun z => speed j z (u z)) s := by
  have hU := Uy_cont j hu
  have h1 := (W_cont hu ht).2.1
  have hp := cart_cont hu ht
  have hr := radial_cont hu ht
  have hdet : ContinuousAt (fun z => det j z (u z)) s := (h1.mul hU).neg.mul hu
  exact (((hp.snd.add continuousAt_const).pow 2).mul hdet).div
    (form_cont hp hr (L_ne ht)) hf

end
end Peak77.Physical

/-! # Trajectories of the angular scalar equation follow the physical field -/
namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r h : ℝ}

structure Valid (j : Bool) (s r : ℝ) : Prop where
  positive : 0 < r
  inside : On j s r
  near : ∀ᶠ z in 𝓝 (s,r), On j z.1 z.2
  smooth : DifferentiableAt ℝ (Function.uncurry (A j true)) (s,r)
  growth : 0 < d2 (A j true) s r
  margin : 0 < Denom j true s r

theorem R_valid (s : ℝ) (hh : h ∈ Scalar.strip j) :
    Valid j s (R j true s h) := by
  let r := R j true s h
  have hr := R_mem (b:=true) (s:=s) hh
  have he : A j true s r < hi j := (A_R hh).trans_lt hh.2
  have hc := (R_A_smooth (b:=true) (s:=s) hh).differentiableAt (by norm_num)
  refine ⟨lt_trans (by norm_num) hr.1, R_tile hh, ?_, hc,
    lt_of_lt_of_le (by norm_num) (R_lower hh), R_denom_pos hh⟩
  have hv : ∀ᶠ z in 𝓝 (s,r), z.2 ∈ Ioo (1/10^6:ℝ) 6 :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hr)
  filter_upwards [hv,hc.continuousAt.eventually (gt_mem_nhds he)] with z hz ha
  exact shape_est.A_tile (Ioo_subset_Icc_self hz) ha.le

private theorem domain (ht : On j s r) :
    Chart.Q (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Chart.Kstar (cart j s r).1 (cart j s r).2 ≠ 0 ∧
    Aux.thetaDen (cart j s r).1 (cart j s r).2 < 0 := by
  rw [cart,Q_eq ht,Kstar_eq ht]
  have hp := Coords.inside (b:=true) ht
  exact ⟨(lt_trans (by norm_num) hp.1).ne',
    neg_ne_zero.mpr ((one_div_pos.mpr (pow_pos G_pos 2)).trans hp.2.1).ne',thetaDen_neg ht⟩

theorem radial_form (hr : Valid j s r) :
    form (cart j s r) (radial j s r) =
      -Aux.thetaDen (cart j s r).1 (cart j s r).2 * Denom j true s r := by
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hD : HasDerivAt (fun u => deficit j (cart j s u)) (d2 (A j true) s r) r := by
    apply (d2_has hr.smooth).congr_of_eventuallyEq
    have h : ContinuousAt (fun u => (s,u)) r := continuousAt_const.prodMk continuousAt_id
    exact (h.eventually hr.near).mono (fun _ hz => deficit_eq hz)
  rw [deficit_form (radial_D hr.inside) hD (L_ne hr.inside) hq hk ht.ne,radial_theta]
  rfl

theorem radial_pos (hr : Valid j s r) : 0 < form (cart j s r) (radial j s r) := by
  rw [radial_form hr]
  exact mul_pos (neg_pos.mpr (domain hr.inside).2.2) hr.margin

theorem multiplier_pos (hr : Valid j s r) : 0 < speed j s r :=
  speed_pos hr.inside hr.positive (radial_pos hr)

private theorem slope_cancel (u z p w rho : ℝ) (hz : z ≠ 0) (hq : z+rho*p ≠ 0) :
    let d := (rho*((p*u-w*z)/(z+rho*p))-u)/z
    u+z*d+rho*(p*d+w) = 0 := by
  dsimp
  field_simp
  ring

theorem trajectory {g : ℝ → ℝ} (hg : g s ∈ Scalar.strip j)
    (hd : HasDerivAt g (sigma * H j true s (g s)) s) :
    HasDerivAt (fun t => location j t (R j true t (g t)))
      (speed j s (R j true s (g s)) • field (location j s (R j true s (g s)))) s := by
  let u := fun t => R j true t (g t)
  let d := (sigma*H j true s (g s)-d1 (A j true) s (u s)) / d2 (A j true) s (u s)
  have hr : Valid j s (u s) := R_valid s hg
  have hu : HasDerivAt u d s := R_along hg hd
  obtain ⟨hq,hk,ht⟩ := domain hr.inside
  have hh : HasDerivAt (fun t => deficit j (cart j t (u t)))
      (d1 (A j true) s (u s) + d2 (A j true) s (u s)*d) s := by
    have hv := along hr.smooth (hasDerivAt_id' s) hu
    simp only [mul_one] at hv
    apply hv.congr_of_eventuallyEq
    exact ((continuousAt_id.prodMk hu.continuousAt).eventually hr.near).mono
      (fun _ hz => deficit_eq hz)
  have hc : d1 (A j true) s (u s) + d2 (A j true) s (u s)*d +
      sigma*(rad j true s (u s)*d+ang j true s (u s)) = 0 :=
    slope_cancel _ _ _ _ _ hr.growth.ne' hr.margin.ne'
  have hz : form (cart j s (u s)) (tangent j s (u s) d) = 0 := by
    rw [deficit_form (tangent_D hr.inside hu) hh (L_ne hr.inside) hq hk ht.ne, tangent_theta,
      hc,mul_zero]
  exact location_D hr.inside hu (radial_pos hr) hz

end
end Peak77.Physical

/-!
# Forward first returns on both peak sheets

Physical time increases with angle. The radial coordinate at angle
zero identifies the outer half of the section, so the other crossing
of the full line lies outside the marked set.
-/
namespace Peak77.Physical
open Quartic77.Fixed Quartic75.Dynamics Set
noncomputable section
set_option autoImplicit false
local notation "D" => (2*Real.pi)
variable {j : Bool} {s h : ℝ}

def line (j : Bool) := lineFor j (R j true 0)
def radius (j : Bool) (h s : ℝ) := R j true s (Scalar.flow (H j) h s)
def path (j : Bool) (h s : ℝ) := location j s (radius j h s)

private theorem full_turn : 0 < D := mul_pos (by norm_num) Real.pi_pos

theorem time_mem (hs : s ∈ Icc 0 D) : s ∈ Scalar.times :=
  ⟨Scalar.zero_time.1.trans_le hs.1, hs.2.trans_lt Scalar.end_time.2⟩

theorem radius_valid (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) (hs : s ∈ Icc 0 D) :
    Valid j s (radius j h s) := R_valid s (Scalar.mem C hh (time_mem hs))

theorem line_mark (hh : h ∈ Scalar.strip j) :
    (line j).mark h = location j 0 (R j true 0 h) := mark (R_tile hh)

theorem mark_energy (hh : h ∈ Scalar.strip j) :
    Chart.energy ((line j).mark h) = F0 + (if j then 0 else eps*Real.log eps) - h := by
  rw [line_mark hh,energy (R_tile hh),A_R hh,base]

theorem path_initial (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h 0 = (line j).mark h := by
  rw [path,radius,Scalar.initial C hh,line_mark (Scalar.launch_subset hh)]

theorem path_terminal (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    path j h D = (line j).mark (Scalar.ret (H j) h) := by
  have hm := Scalar.mem C hh Scalar.end_time
  have he := R_period (b:=true) (s:=0) hm
  rw [zero_add] at he
  rw [path,radius,he,location_period,Scalar.ret,line_mark hm]

theorem first_segment (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) :
    ∃ a : Segment field, a.path 0 = (line j).mark h ∧
      a.path a.T = (line j).mark (Scalar.ret (H j) h) ∧
      a.path '' Ioo 0 a.T = path j h '' Ioo 0 D := by
  let l := fun s => speed j s (radius j h s)
  have hc : ContinuousOn l (Icc 0 D) := by
    intro s hs
    have hv := radius_valid C hh hs
    have hm := Scalar.mem C hh (time_mem hs)
    have hd := Scalar.ode C hh (time_mem hs)
    exact (speed_cont (R_along (b:=true) hm hd).continuousAt hv.inside
      (radial_pos hv).ne').continuousWithinAt
  have hp : ∀ s ∈ Icc 0 D, 0 < l s := fun _ hs => multiplier_pos (radius_valid C hh hs)
  have hd : ∀ s ∈ Icc 0 D, HasDerivAt (path j h) (l s • field (path j h s)) s :=
    fun _ hs => trajectory (Scalar.mem C hh (time_mem hs)) (Scalar.ode C hh (time_mem hs))
  obtain ⟨a,h0,hD,he⟩ := segment_pos full_turn hc hp hd
  exact ⟨a,h0.trans (path_initial C hh),hD.trans (path_terminal C hh),he⟩

theorem line_regular (hh : h ∈ Scalar.strip j) :
    ContDiffAt ℝ 1 (line j).param h ∧ deriv (line j).param h ≠ 0 := by
  have hv := R_valid 0 hh
  have hs : ContDiffAt ℝ 1 (R j true 0) h :=
    (R_smooth (b:=true) (s:=0) hh).comp (f:=fun t => (0,t)) h (by fun_prop)
  have hf := sectionZ_smooth hv.inside
  refine ⟨hf.comp h hs, ?_⟩
  have hd := (hf.differentiableAt_one.hasDerivAt.comp h (R_h (b:=true) (s:=0) hh)).deriv
  change deriv (sectionZ j ∘ R j true 0) h ≠ 0
  rw [hd]
  exact mul_ne_zero (sectionZ_regular hv.inside) (inv_ne_zero hv.growth.ne')

theorem line_injective (j : Bool) : InjOn (line j).param (Scalar.strip j) := by
  intro x hx y hy he
  have hm : (line j).mark x = (line j).mark y := by rw [Line.mark,Line.mark,he]
  have hv := congrArg Chart.energy hm
  rw [mark_energy hx,mark_energy hy] at hv
  exact sub_right_inj.mp hv

def band (C : Scalar.Bounds j (H j)) : Band field (Scalar.launch j) (Scalar.ret (H j)) where
  line := line j
  backward := false
  segment := fun _ hh => (first_segment C hh).choose
  initial := fun _ hh => (first_segment C hh).choose_spec.1
  terminal := fun _ hh => (first_segment C hh).choose_spec.2.1
  avoids := by
    rintro h hh t ht ⟨q,hq,he⟩
    have hmem : (line j).mark q ∈ path j h '' Ioo 0 D :=
      (first_segment C hh).choose_spec.2.2 ▸ ⟨t,ht,he.symm⟩
    obtain ⟨s,hs,hs'⟩ := hmem
    have hv := radius_valid C hh (Ioo_subset_Icc_self hs)
    have hz := R_valid 0 (Scalar.launch_subset hq)
    rw [line_mark (Scalar.launch_subset hq),path] at hs'
    exact avoids hs hv.inside hz.inside hv.positive hz.positive hs'
  isOpen := isOpen_Ioo
  injective := (line_injective j).mono Scalar.launch_subset
  regular := fun _ hh => (line_regular (Scalar.launch_subset hh)).1.contDiffWithinAt
  transverse := by
    intro h hh
    have hs := Scalar.launch_subset hh
    have hv := R_valid 0 hs
    refine ⟨(line_regular hs).2, ?_⟩
    rw [line_mark hs]
    exact transverse hv.inside (radial_pos hv)

theorem band_point (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    ∃ s ∈ Icc 0 D, ((band C).segment h hh).path t = path j h s := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact ⟨0,⟨le_rfl,full_turn.le⟩,
      (first_segment C hh).choose_spec.1.trans (path_initial C hh).symm⟩
  rcases ht.2.eq_or_lt with he | ht₁
  · rw [he]
    exact ⟨D,⟨full_turn.le,le_rfl⟩,
      (first_segment C hh).choose_spec.2.1.trans (path_terminal C hh).symm⟩
  have hm : ((band C).segment h hh).path t ∈ path j h '' Ioo 0 D := by
    rw [← (first_segment C hh).choose_spec.2.2]
    exact ⟨t,⟨ht₀,ht₁⟩,rfl⟩
  obtain ⟨s,hs,he⟩ := hm
  exact ⟨s,Ioo_subset_Icc_self hs,he.symm⟩

theorem band_side (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    (if j then 0 < (((band C).segment h hh).path t).2 else (((band C).segment h hh).path t).2 < 0) ∧
      Chart.ellipse (((band C).segment h hh).path t) < 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact side (radius_valid C hh hs).inside

theorem band_W (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    let p := ((band C).segment h hh).path t
    if j then 0 < Aux.W (Aux.toPlane p).1 (Aux.toPlane p).2 else Aux.W (Aux.toPlane p).1 (Aux.toPlane p).2 < 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  rw [he]
  exact sheet (radius_valid C hh hs).inside

theorem band_energy (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    |Chart.energy (((band C).segment h hh).path t) - Chart.energy ((line j).mark h)| ≤ tiny := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm,base,
    mark_energy (Scalar.launch_subset hh),sub_sub_sub_cancel_left,abs_sub_comm]
  exact Scalar.drift C hh (time_mem hs)

theorem base_bounds (j : Bool) : -(1/2) < base j ∧ base j ≤ 0 := by
  have hs : eps ≤ 1/10^16 := by
    have h := pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (by norm_num : (1/100:ℝ) ≤ 1)) (by decide : 1 ≤ 10)
    rw [pow_one] at h
    exact (eps_small.le.trans h).trans (tiny_le 16 (by decide))
  have hl : -(2*10^9) ≤ Real.log eps := by
    rw [eps_power,Real.log_pow]
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
    norm_num at he ⊢
    linarith only [he]
  have h1 := mul_le_mul_of_nonneg_left hl eps_pos.le
  have h2 := mul_nonpos_of_nonneg_of_nonpos eps_pos.le
    (Real.log_nonpos eps_pos.le (hs.trans (by norm_num)))
  cases j <;> simp only [base,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [F0_bounds.1,F0_bounds.2,h1,h2,hs]

theorem band_height (C : Scalar.Bounds j (H j)) (hh : h ∈ Scalar.launch j) {t : ℝ}
    (ht : t ∈ Icc 0 ((band C).segment h hh).T) :
    Chart.energy (((band C).segment h hh).path t) ∈ Ioo (-4) 0 := by
  obtain ⟨s,hs,he⟩ := band_point C hh ht
  have hm := Scalar.mem C hh (time_mem hs)
  rw [he,path,energy (radius_valid C hh hs).inside,radius,A_R hm]
  have hu : hi j ≤ 293/100 := by cases j <;> norm_num [hi]
  constructor <;> linarith only [hm.1,hm.2,hu,(base_bounds j).1,(base_bounds j).2]

end
end Peak77.Physical
