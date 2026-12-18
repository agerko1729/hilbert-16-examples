import Quartic77.Exterior.PeakBase
import Quartic77.Flow.CCStretch
import Quartic75.Flow.LMPolarDeriv
import Quartic77.Flow.CCTile

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPData, EPCoordsBase, EPTile, EPCoordsBound, EPCoords, EPCoordsDer. -/

/-! # Peak coordinates on the two negative-level components -/
namespace Peak77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false

export Cap77 (eps sigma ep theta eps_pos sigma_pos sigma_le eps_power)
export Cap75 (d1 d2 FN FN₁ PairBound Twin along d1_eq d2_eq d1_has d2_has d1_smooth d2_smooth)
export Center77 (G tiny G_pos G_ge G_ten G_one G_mono G_step tiny_pos suppressed tiny_le
  tiny_small tiny_bounds eps_eq eps_small stretch stretch_pos stretch_eq stretch_smooth
  stretch_mono stretch_deriv_pos stretch_nominal stretch_deriv_nominal stretch_second_nominal
  sgn rate)

def W (j : Bool) (v u : ℝ) := sgn j*w v u
def point (j : Bool) (v u : ℝ) : ℝ × ℝ := (c*u+e*W j v u, -e*u+c*W j v u)
def wall (j : Bool) (v u : ℝ) := (point j v u).2+d
def Jlog (j b : Bool) (v u : ℝ) :=
  if j then wall true v u else (v-u0)*g v u/stretch b 1
def K (j b : Bool) (v u : ℝ) := k v-ep b*Aux.shift u (W j v u)

def zmin (j : Bool) : ℝ := if j then 875/1000 else 40/1000
def tile (j : Bool) (v u : ℝ) : Prop := vmin < v ∧ 1/G ≤ k v ∧ zmin j ≤ Z v u
def B (j b : Bool) (v u : ℝ) :=
  let t := max vmin v
  F0 - Real.log (max (1/1000) (Z t u)) -
    Real.log (max (1/G^2) (K j b t u))/Chart.m - ep b*Real.log (max (1/10^6) (Jlog j b t u))

def V (s r : ℝ) := v0+r*Real.cos s
def Y (s r : ℝ) := 1+r*Real.sin s
def z (b : Bool) (y : ℝ) := stretch b y/stretch b 1
def U (j b : Bool) (v y : ℝ) := if j then 1-y else (v-u0)*(z b y-1)
def X (j b : Bool) (s r : ℝ) := U j b (V s r) (Y s r)
def depth (j b : Bool) (y : ℝ) := if j then 0 else stretch b y-(y^3+ep b*y)
def A (j b : Bool) (s r : ℝ) := B j b (V s r) (X j b s r) + depth j b (Y s r)
def hi (j : Bool) : ℝ := if j then 1/1000 else 293/100
def R (j b : Bool) (s h : ℝ) :=
  Classical.epsilon (fun r : ℝ => r ∈ Set.Ioo (1/10^6) 6 ∧ A j b s r = h)

end
end Peak77

/-! # Algebraic identities for the peak charts -/
namespace Peak77.Coords
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {v u : ℝ}

theorem q_pos : 0 < q := lt_trans (by norm_num) Chart.q_bounds.1
theorem p_pos : 0 < p := lt_trans (by norm_num) Chart.p_bounds.1
theorem c_pos : 0 < c := lt_trans (by norm_num) Chart.rotation_bounds.1
theorem e_pos : 0 < e := lt_trans (by norm_num) Chart.rotation_bounds.2.2.1
theorem a_pos : 0 < a := add_pos_of_pos_of_nonneg p_pos
  (div_nonneg (mul_nonneg q_pos.le (sq_nonneg _)) (sq_nonneg _))

theorem shape (v u : ℝ) : Z v u + u^2 + wSq v u = 1 := by
  unfold Z wSq
  field_simp [q_pos.ne']
  ring

theorem radicand (v u : ℝ) : (q-p)*wSq v u = 1-p+p*Z v u + k v := by
  unfold Z wSq
  field_simp [q_pos.ne']
  ring

theorem Uid (j : Bool) (v u : ℝ) : Aux.U (point j v u).1 (point j v u).2 = u := by
  change c*(c*u+e*W j v u)-e*(-e*u+c*W j v u) = u
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  linear_combination u*hr

theorem Wid (j : Bool) (v u : ℝ) : Aux.W (point j v u).1 (point j v u).2 = W j v u := by
  change e*(c*u+e*W j v u)+c*(-e*u+c*W j v u) = _
  have hr : c^2+e^2 = 1 := Chart.unit_rotation
  linear_combination W j v u*hr

/-- Completing the square in the wall equation determines its two roots. -/
theorem wall_sq (v : ℝ) : w0 v ^ 2 = wSq v (u0-v) := by
  have ha : a*c^2 = p*c^2+q*e^2 := by unfold a; field_simp [c_pos.ne']
  have hu : u0*(a*c^2) = q*e*d := div_mul_cancel₀ _ (mul_ne_zero a_pos.ne' (pow_ne_zero _ c_pos.ne'))
  have hk : 1-k0 + a*u0^2 = q*d^2/c^2 := by
    unfold k0 u0
    field_simp [a_pos.ne',c_pos.ne']
    linear_combination -q*d^2*ha
  have hk' := (eq_div_iff (pow_ne_zero 2 c_pos.ne')).mp hk
  unfold wSq w0 k
  rw [div_pow,div_eq_div_iff (pow_ne_zero _ c_pos.ne') q_pos.ne']
  linear_combination -(v-u0)^2*ha - 2*(v-u0)*hu - hk'

theorem w_pos (v u : ℝ) : 0 < w v u :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem W_abs (j : Bool) (v u : ℝ) : |W j v u| = w v u := by
  cases j <;> simp [W,sgn,abs_of_pos (w_pos v u)]

theorem stretch_one (b : Bool) : 1/2 ≤ stretch b 1 ∧ stretch b 1 ≤ 2 := by
  have h := abs_le.mp (Center77.stretch_close (Y:=1) (by norm_num))
  have he : stretch false 1 = 1 := by norm_num [stretch_nominal]
  cases b
  · norm_num [he]
  · constructor <;> linarith only [h.1,h.2,tiny_small,he]

end
end Peak77.Coords

/-! # Bounds on the common domain of the peak charts -/
namespace Peak77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
variable {v u : ℝ} {j : Bool}

namespace Coords

theorem Z_lower (ht : tile j v u) : 40/1000 ≤ Z v u :=
  le_trans (by cases j <;> norm_num [zmin]) ht.2.2

theorem wSq_lower (ht : tile j v u) : 25/10000 ≤ wSq v u := by
  have h := mul_le_mul_of_nonneg_left (Z_lower ht) p_pos.le
  have hk := (one_div_pos.mpr G_pos).trans_le ht.2.1
  apply le_of_mul_le_mul_left _ (show 0 < q-p by linarith only [q_bounds.1,p_bounds.2])
  rw [radicand]
  linarith only [h,hk,q_bounds.2,p_bounds.2]

theorem u_upper (ht : tile j v u) : |u| ≤ 1 := by
  have hp := shape v u
  rw [abs_le]
  constructor <;> nlinarith only [hp,wSq_lower ht,Z_lower ht]

theorem wSq_upper (ht : tile j v u) : wSq v u ≤ 1 := by
  linarith only [shape v u,Z_lower ht,sq_nonneg u]

theorem v_upper (ht : tile j v u) : v ≤ 22/10 := by
  have h1 := mul_le_mul_of_nonneg_left (wSq_upper ht) q_pos.le
  rw [wSq,mul_div_cancel₀ _ q_pos.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (show u^2 ≤ 1 by linarith only [shape v u,Z_lower ht,wSq_lower ht]) p_pos.le
  have h3 := mul_le_mul_of_nonneg_right a_bounds.1.le (sq_nonneg v)
  unfold k at h1
  nlinarith only [h1,h2,h3,q_bounds.2,p_bounds.2,k0_bounds.2]

theorem v_range (ht : tile j v u) : v ∈ Set.Icc vmin 7 :=
  ⟨ht.1.le,(v_upper ht).trans (by norm_num)⟩

theorem w_unclip (ht : tile j v u) : w v u = Real.sqrt (wSq v u) := by
  rw [w,max_eq_right (le_trans (by norm_num) (wSq_lower ht))]

theorem w_sq (ht : tile j v u) : w v u ^ 2 = wSq v u := by
  rw [w_unclip ht,Real.sq_sqrt (le_trans (by norm_num) (wSq_lower ht))]

theorem W_sq (ht : tile j v u) : W j v u ^ 2 = wSq v u := by
  rw [← sq_abs,W_abs,w_sq ht]

theorem w_bounds (ht : tile j v u) : 5/100 ≤ w v u ∧ w v u ≤ 1 := by
  constructor
  · nlinarith only [w_pos v u,w_sq ht,wSq_lower ht]
  · nlinarith only [w_sq ht,wSq_upper ht]

theorem Qid (ht : tile j v u) : Aux.Q u (W j v u) = Z v u := by
  rw [Aux.Q,W_sq ht]
  linarith only [shape v u]

theorem Kid (ht : tile j v u) : Aux.K u (W j v u) = -k v := by
  rw [Aux.K,W_sq ht,wSq]
  change 1-p*u^2-q*((1-p*u^2+k v)/q) = _
  rw [mul_div_cancel₀ _ q_pos.ne']
  ring

end Coords

theorem tile_base (j : Bool) : tile j v0 0 := by
  refine ⟨vmin_bounds.2.trans (by norm_num [v0]),?_,?_⟩
  · exact (one_div_le_one_div_of_le (by norm_num) (G_ge 3 (by decide))).trans
      (le_trans (by norm_num) kref_bounds.1.le)
  · have he : 0 ≤ 1-p/q := sub_nonneg.mpr
      ((div_le_one Coords.q_pos).mpr (by linarith only [p_bounds.2,q_bounds.1]))
    have h : Z v0 l ≤ Z v0 0 := by unfold Z; linarith only [mul_nonneg he (sq_nonneg l)]
    exact le_trans (by cases j <;> norm_num [zmin]) (Zref_bounds.1.le.trans h)

theorem coords (ht : tile j v u) : |v| ≤ 3 ∧ |u| ≤ 1 := by
  rw [abs_of_pos (lt_trans (by linarith only [vmin_bounds.1]) ht.1)]
  exact ⟨(Coords.v_upper ht).trans (by norm_num),Coords.u_upper ht⟩

end
end Peak77

/-! # Bounds before the level condition removes the clips -/
namespace Peak77.Coords
open Quartic77.Fixed Set
open Cap77.Geom (prod plus minus)
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j b : Bool}

theorem v_gap (hv : vmin ≤ v) : 1/100 ≤ v-u0 := by
  linarith only [hv,vmin_bounds.1,u0_bounds.2]

theorem w0_lower (hv : vmin ≤ v) : 30/100 ≤ w0 v := by
  unfold w0
  apply (le_div_iff₀ c_pos).mpr
  linarith only [c_bounds.2,d_bounds.1,
    mul_nonneg e_pos.le (show 0 ≤ v-u0 by linarith only [v_gap hv])]

theorem factor : 0 ≤ c*p/q ∧ c*p/q ≤ 92/1000 := by
  refine ⟨(div_pos (mul_pos c_pos p_pos) q_pos).le,(div_le_iff₀ q_pos).mpr ?_⟩
  linarith only [mul_le_mul c_bounds.2.le p_bounds.2.le p_pos.le (by norm_num),q_bounds.1]

theorem k_upper (hv : v ∈ Icc vmin 7) : k v ≤ 150 := by
  unfold k
  nlinarith only [mul_le_mul_of_nonneg_right a_bounds.2.le (sq_nonneg v),
    hv.1,hv.2,vmin_bounds.1,k0_bounds.1]

theorem w_upper (hv : v ∈ Icc vmin 7) (u : ℝ) : w v u ≤ 4 := by
  have hw : wSq v u ≤ 16 := (div_le_iff₀ q_pos).mpr
    (by linarith only [k_upper hv,mul_nonneg p_pos.le (sq_nonneg u),q_bounds.1])
  unfold w
  exact (Real.sqrt_le_sqrt (max_le (by norm_num) hw)).trans (by norm_num)

theorem perturbation (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    |ep b * Aux.shift u (W j v u)| ≤ 1/(2*G) := by
  have hw : |W j v u| ≤ 4 := by rw [W_abs]; exact w_upper hv u
  have ha : |Aux.shift u (W j v u)| ≤ 10^6 :=
    (plus (prod Cap77.Geom.uU hu) (prod Cap77.Geom.uW hw)).trans (by norm_num)
  have hs : G*tiny ≤ 1/G := by
    simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)
  rw [show 1/(2*G) = (1/G)/2 by ring]
  linarith only [prod (Center77.Geom.ep_tiny b) ha,hs,tiny_pos,
    mul_le_mul_of_nonneg_right (G_ge 7 (by decide)) tiny_pos.le]

theorem j_upper (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    Jlog j b v u ≤ 10^6 := by
  cases j
  · have hp : 0 < w v u+w0 v := add_pos (w_pos _ _) (w0_pos hv.1)
    have h1 : -(6000:ℝ) ≤ (c*p/q)*(u-(v-u0)) := by
      have h := mul_le_mul_of_nonneg_left
        (show -(6000:ℝ) ≤ u-(v-u0) by linarith only [hv.2,(abs_le.mp hu).1,u0_bounds.1]) factor.1
      linarith only [h,factor.2]
    have h2 : -(24000:ℝ) ≤ (c*p/q)*(u-(v-u0))/(w v u+w0 v) :=
      (le_div_iff₀ hp).mpr (by linarith only [w0_lower hv.1,w_pos v u,h1])
    have h3 : g v u ≤ 25000 := by unfold g; linarith only [h2,e_bounds.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ v-u0 by linarith only [v_gap hv.1])
    change (v-u0)*g v u / stretch b 1 ≤ _
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) (stretch_one b).1)).mpr
    linarith only [h4,hv.2,u0_bounds.1,(stretch_one b).1]
  · change -e*u+c*(1*w v u)+d ≤ _
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 e_pos.le,
      mul_le_mul_of_nonneg_left (w_upper hv u) c_pos.le,e_bounds.2,c_bounds.2,d_bounds.2]

theorem regular (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    |ep b * Real.log (max (1/10^6) (Jlog j b v u))| ≤ 1/10^6 := by
  let t := max (1/10^6) (Jlog j b v u)
  have hl : 1/10^6 ≤ t := le_max_left _ _
  have hr : t ≤ 10^6 := max_le (by norm_num) (j_upper hv hu)
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) hl
  have hd : t⁻¹ ≤ 10^6 := by rw [← one_div,div_le_iff₀ hp]; linarith only [hl]
  have he : |Real.log t| ≤ 10^6 := abs_le.mpr
    ⟨by linarith only [Real.one_sub_inv_le_log_of_pos hp,hd],
      by linarith only [Real.log_le_sub_one_of_pos hp,hr]⟩
  exact (prod (Center77.Geom.ep_tiny b) he).trans (by linarith only [tiny_le 12 (by decide)])

end
end Peak77.Coords

/-! # The wall factor and strict margins for the logarithms -/
namespace Peak77.Coords
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j b : Bool}

theorem g_lower (ht : tile j v u) : 4/100 ≤ g v u := by
  have hp := add_pos (w_pos v u) (w0_pos ht.1.le)
  have hu : u-(v-u0) ≤ 1 := by linarith only [le_of_abs_le (u_upper ht),v_gap ht.1.le]
  have hd : (c*p/q)*(u-(v-u0))/(w v u + w0 v) ≤ 31/100 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left hu factor.1,factor.2,w0_lower ht.1.le,w_pos v u]
  unfold g
  linarith only [e_bounds.1,hd]

theorem wall_upper (ht : tile true v u) : 1/10 ≤ wall true v u := by
  have hz : 875/1000 ≤ Z v u := ht.2.2
  have hu : u ≤ 36/100 := by nlinarith only [hz,shape v u,wSq_lower ht]
  change _ ≤ -e*u + c*(1*w v u) + d
  linarith only [mul_le_mul_of_nonneg_left hu e_pos.le,
    mul_pos c_pos (w_pos v u),e_bounds.2,d_bounds.1]

theorem wall_lower (ht : tile false v u) :
    -wall false v u = (v-u0+u)*g v u := by
  have hh : w v u ^2 - w0 v ^2 = -(p/q)*(u-(v-u0))*(v-u0+u) := by
    rw [w_sq ht,wall_sq,wSq,wSq]
    ring
  have he : w v u-w0 v = -(p/q)*(u-(v-u0))*(v-u0+u)/(w v u + w0 v) :=
    (eq_div_iff (add_pos (w_pos v u) (w0_pos ht.1.le)).ne').mpr (by linarith only [hh])
  have hc : c*w0 v = d+e*(v-u0) := mul_div_cancel₀ _ c_pos.ne'
  change -(-e*u + c*(-1*w v u)+d) = _
  unfold g
  linear_combination c*he + hc

theorem J_lower (ht : tile j v u) : 1/10^5 ≤ Jlog j b v u := by
  cases j
  · change _ ≤ (v-u0)*g v u / stretch b 1
    apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num) (stretch_one b).1)).mpr
    linarith only [mul_le_mul (v_gap ht.1.le) (g_lower ht) (by norm_num)
      (show 0 ≤ v-u0 by linarith only [v_gap ht.1.le]),(stretch_one b).2]
  · exact le_trans (by norm_num) (wall_upper ht)

theorem K_lower (ht : tile j v u) : 1/(2*G) ≤ K j b v u := by
  have hh := perturbation (j:=j) (b:=b) (v_range ht) ((u_upper ht).trans (by norm_num))
  unfold K
  linarith only [ht.2.1,le_of_abs_le hh,show 1/G = 2*(1/(2*G)) by ring]

theorem range (ht : tile j v u) :
    1/100 ≤ Z v u ∧ 1/(2*G) ≤ K j b v u ∧ 1/10^5 ≤ Jlog j b v u :=
  ⟨le_trans (by norm_num) (Z_lower ht),K_lower ht,J_lower ht⟩

theorem inside (ht : tile j v u) :
    1/1000 < Z v u ∧ 1/G^2 < K j b v u ∧ 1/10^6 < Jlog j b v u := by
  have hh := range (b:=b) ht
  have hg : 2*G < G^2 := by nlinarith only [G_ten]
  exact ⟨lt_of_lt_of_le (by norm_num) hh.1,
    (one_div_lt_one_div_of_lt (mul_pos (by norm_num) G_pos) hg).trans_le hh.2.1,
    lt_of_lt_of_le (by norm_num) hh.2.2⟩

theorem B_eq (ht : tile j v u) : B j b v u =
    F0 - Real.log (Z v u) - Real.log (K j b v u) / Chart.m - ep b * Real.log (Jlog j b v u) := by
  have hh := inside (b:=b) ht
  simp only [B,max_eq_right ht.1.le,max_eq_right hh.1.le,
    max_eq_right hh.2.1.le,max_eq_right hh.2.2.le]

theorem B_nominal (ht : tile j v u) : B j false v u =
    F0 - Real.log (Z v u) - Real.log (k v) / Chart.m := by
  rw [B_eq ht]
  simp only [K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]

end
end Peak77.Coords

/-! # Differentiation on either sheet of the peak chart -/
namespace Peak77.Coords
open Quartic77.Fixed Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {v u : ℝ} {j : Bool}

theorem wSq_smooth : ContDiff ℝ 2 (uncurry wSq) := by
  unfold uncurry wSq k
  fun_prop

theorem w_open (hs : 1/1000 < wSq v u) : ∀ᶠ z in 𝓝 (v,u), 1/1000 < wSq z.1 z.2 :=
  wSq_smooth.continuous.continuousAt.eventually (lt_mem_nhds hs)

theorem w_near (hs : 1/1000 < wSq v u) :
    uncurry w =ᶠ[𝓝 (v,u)] (fun z => Real.sqrt (wSq z.1 z.2)) := by
  filter_upwards [w_open hs] with z hz
  change w z.1 z.2 = _
  rw [w,max_eq_right hz.le]

theorem w_smooth₀ (hs : 1/1000 < wSq v u) : ContDiffAt ℝ 2 (uncurry w) (v,u) := by
  have hn : uncurry wSq (v,u) ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  exact (wSq_smooth.contDiffAt.sqrt hn).congr_of_eventuallyEq (w_near hs)

theorem w_margin (ht : tile j v u) : 1/1000 < wSq v u :=
  lt_of_lt_of_le (by norm_num) (wSq_lower ht)

theorem W_smooth (ht : tile j v u) : ContDiffAt ℝ 2 (uncurry (W j)) (v,u) :=
  contDiffAt_const.mul (w_smooth₀ (w_margin ht))

theorem wv (hs : 1/1000 < wSq v u) : d1 w v u = a/q*v*(w v u)⁻¹ := by
  have hn : wSq v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  have ht : HasDerivAt (fun t => wSq t u) (2*a*v/q) v := by
    apply ((((((hasDerivAt_id' v).pow 2).const_mul a).sub_const k0).const_add
      (1-p*u^2)).div_const q).congr_deriv
    norm_num
    ring
  have he := (w_near hs).comp_tendsto (show ContinuousAt (fun t => (t,u)) v by fun_prop)
  refine ((ht.sqrt hn).congr_of_eventuallyEq he).deriv.trans ?_
  rw [w,max_eq_right hs.le]
  ring

theorem wu (hs : 1/1000 < wSq v u) : d2 w v u = -p/q*u*(w v u)⁻¹ := by
  have hn : wSq v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hs)
  have ht : HasDerivAt (wSq v) (-2*p*u/q) u := by
    apply ((((((hasDerivAt_id' u).pow 2).const_mul p).const_sub 1).add_const
      (k v)).div_const q).congr_deriv
    norm_num
    ring
  have he := (w_near hs).comp_tendsto (show ContinuousAt (fun t => (v,t)) u by fun_prop)
  refine ((ht.sqrt hn).congr_of_eventuallyEq he).deriv.trans ?_
  rw [w,max_eq_right hs.le]
  ring

theorem Wv (ht : tile j v u) : d1 (W j) v u = a*v/(q*W j v u) := by
  have hh := (w_smooth₀ (w_margin ht)).differentiableAt (by norm_num)
  refine ((d1_has hh).const_mul (sgn j)).deriv.trans ?_
  rw [wv (w_margin ht)]
  cases j <;> simp only [W,sgn,Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem Wu (ht : tile j v u) : d2 (W j) v u = -p*u/(q*W j v u) := by
  have hh := (w_smooth₀ (w_margin ht)).differentiableAt (by norm_num)
  refine ((d2_has hh).const_mul (sgn j)).deriv.trans ?_
  rw [wu (w_margin ht)]
  cases j <;> simp only [W,sgn,Bool.false_eq_true,if_false,if_true,div_eq_mul_inv,mul_inv_rev] <;> ring

end
end Peak77.Coords
