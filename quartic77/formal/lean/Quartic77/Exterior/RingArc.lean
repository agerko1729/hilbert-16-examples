import Quartic77.Exterior.RingBase
import Quartic77.Exterior.AnnularPhysical
import Quartic77.Macro.LOPotential
import Quartic77.Macro.LOPower
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/- Adapted from Quartic75.Exterior EANominalGraph, EANominalWall, EANominalAngles, ARRange, EANominalArc, EANominalPass, EANominalContour, EANominal. -/

/-! # The regular negative levels of an annular chart -/
namespace Annular77.Nominal
open Quartic77.Fixed Set Function
open Quartic77.Fixed.Dyadic.ChordForm (height)
export Peak77.Nominal (Curve)
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h s : ℝ}

structure Graph (j : Bool) (h : ℝ) where
  r : ℝ → ℝ
  smooth : ∀ s, ContDiffAt ℝ 1 r s
  positive : ∀ s, 0 < r s
  periodic : Periodic r (2*π)
  tile' : ∀ s, tile j (V s (r s)) (X j false s (r s))
  level : ∀ s, A j false s (r s) = h
  large : 554/100 < h

def graph (hh : h ∈ Scalar.strip j) : Graph j h where
  r s := R j false s h
  smooth s := (R_smooth (j:=j) (b:=false) (s:=s) hh).comp
    (f:=fun t => (t,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem hh).1
  periodic s := R_period hh
  tile' _ := R_tile hh
  level _ := A_R hh
  large := hh.1

namespace Graph
variable (G : Graph j h)

def v (s : ℝ) := V s (G.r s)
def y (s : ℝ) := Y s (G.r s)
def u (s : ℝ) := fan false (G.y s)
def x (s : ℝ) := xCoord j (G.v s) (G.u s)
def t (s : ℝ) := yCoord j (G.v s) (G.u s)
theorem tile_at (s : ℝ) : tile j (G.v s) (G.u s) := G.tile' s
theorem strip (s : ℝ) : G.v s ∈ Icc 0 M := tile_strip (G.tile_at s)

theorem v_smooth (s : ℝ) : ContDiffAt ℝ 1 G.v s :=
  contDiffAt_const.sub ((G.smooth s).mul Real.contDiff_cos.contDiffAt)
theorem y_smooth (s : ℝ) : ContDiffAt ℝ 1 G.y s := (G.smooth s).mul Real.contDiff_sin.contDiffAt
theorem y_cont : Continuous G.y := continuous_iff_continuousAt.mpr (fun s => (G.y_smooth s).continuousAt)
theorem u_smooth (s : ℝ) : ContDiffAt ℝ 1 G.u s :=
  ((Fan.smooth false).of_le (by norm_num)).contDiffAt.comp s (G.y_smooth s)
theorem x_smooth (s : ℝ) : ContDiffAt ℝ 1 G.x s :=
  ((Physical.x_smooth (G.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (G.v t,G.u t)) s ((G.v_smooth s).prodMk (G.u_smooth s))
theorem t_smooth (s : ℝ) : ContDiffAt ℝ 1 G.t s :=
  ((Physical.y_smooth (G.tile_at s)).of_le (by norm_num)).comp
    (f:=fun t => (G.v t,G.u t)) s ((G.v_smooth s).prodMk (G.u_smooth s))

def curve : Curve where
  x := G.x
  u s := Aux.U (G.x s) (G.t s)
  w s := Aux.W (G.x s) (G.t s)
  x_smooth := G.x_smooth
  u_smooth s := (contDiffAt_const.mul (G.x_smooth s)).sub (contDiffAt_const.mul (G.t_smooth s))
  w_smooth s := (contDiffAt_const.mul (G.x_smooth s)).add (contDiffAt_const.mul (G.t_smooth s))
  pos s := by
    change 0 < Chart.Q _ _ ∧ Chart.K _ _ < 0
    have ht := G.tile_at s
    change 0 < Chart.Q (point j _ _).1 (point j _ _).2 ∧ Chart.K (point j _ _).1 (point j _ _).2 < 0
    rw [Physical.Q_eq ht, Physical.K_eq ht, neg_lt_zero]
    exact ⟨(one_div_pos.mpr G_pos).trans_le (Coords.Z_lower ht),(one_div_pos.mpr G_pos).trans_le (Coords.k_lower ht)⟩

theorem qeq (s : ℝ) : G.curve.z s = Z j (G.v s) (G.u s) := Physical.Q_eq (G.tile_at s)
theorem keq (s : ℝ) : Aux.K (G.curve.u s) (G.curve.w s) = -k j (G.v s) (G.u s) :=
  Physical.K_eq (G.tile_at s)

theorem v_period (s : ℝ) : G.v (s+2*π) = G.v s := by simp only [v,V,G.periodic s,Real.cos_add_two_pi]
theorem y_period (s : ℝ) : G.y (s+2*π) = G.y s := by simp only [y,Y,G.periodic s,Real.sin_add_two_pi]
theorem x_period (s : ℝ) : G.x (s+2*π) = G.x s := by simp only [x,u,G.v_period,G.y_period]
theorem t_period (s : ℝ) : G.t (s+2*π) = G.t s := by simp only [t,u,G.v_period,G.y_period]

structure Part (inner : Bool) (s : ℝ) : Prop where
  level : height (G.curve.u s) (G.curve.w s) = -h
  edge : Ring77.Edge inner (G.curve.z s) (-Aux.K (G.curve.u s) (G.curve.w s))

theorem energy (hy : |G.y s| ≤ 1) :
    -Real.log (Z j (G.v s) (G.u s)) - Real.log (k j (G.v s) (G.u s)) / Chart.m = h := by
  have he : B j false (G.v s) (G.u s) + depth false (G.y s) = h := G.level s
  rwa [(Fan.middle hy).1,add_zero,Coords.B_nominal (G.tile_at s)] at he

theorem height_eq (hy : |G.y s| ≤ 1) : height (G.curve.u s) (G.curve.w s) = -h := by
  change Real.log (G.curve.z s) + Real.log (Aux.K _ _)/Chart.m = -h
  rw [G.qeq,G.keq,Real.log_neg_eq_log]
  linarith only [G.energy hy]

theorem narrow (hy : |G.y s| ≤ 1) (hv : cut ≤ G.v s) :
    k j (G.v s) (G.u s) < 1/10^30 ∧ w0 < G.v s := by
  have hw := G.strip s
  have hz := hv.trans (Coords.Z_strip (j:=j) (u:=G.u s) hw).1
  have hk : k j (G.v s) (G.u s) < 1/10^30 := by
    by_contra! hn
    linarith only [Shape.mid_band hz hn,G.energy hy,G.large]
  refine ⟨hk,?_⟩
  have he : (M-G.v s)*(1/100) ≤ k j (G.v s) (G.u s) := by
    rw [Coords.k_factored hw hv]
    have ht : M-G.v s ≤ (M-G.v s)*coeff j (G.v s) (G.u s) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hw.2) (Coords.coeff_bounds hw hv).1
    exact mul_le_mul ht (Coords.J_bounds hw).1 (by norm_num) ((sub_nonneg.mpr hw.2).trans ht)
  unfold M at he
  unfold w0
  linarith only [he,hk]

theorem outer (hy : |G.y s| ≤ 1) (hc : 0 ≤ Real.cos s) : G.Part false s := by
  have hu : G.v s ≤ w0 := sub_le_self _ (mul_nonneg (G.positive s).le hc)
  have hv : G.v s < cut := by
    by_contra! hn
    exact hu.not_gt (G.narrow hy hn).2
  refine ⟨G.height_eq hy,?_⟩
  rw [G.qeq,G.keq,neg_neg,Coords.Z_small hv.le]
  refine ⟨hv,?_⟩
  rw [Coords.k_eq (G.strip s),Coords.Z_small hv.le]
  have hs := mul_le_mul p_bounds.2.le hv.le (G.strip s).1 (by norm_num)
  have hq : 0 ≤ q-p := by linarith only [q_bounds.1,p_bounds.2]
  unfold cut at hs
  linarith only [p_sharp.1,hs,mul_nonneg hq (sq_nonneg (W j (G.v s) (G.u s)))]

theorem inner (hy : |G.y s| ≤ 1) (hc : Real.cos s ≤ 0) : G.Part true s := by
  have hu : w0 ≤ G.v s := by
    unfold v V
    linarith only [mul_nonpos_of_nonneg_of_nonpos (G.positive s).le hc]
  have hv := (show cut < w0 by norm_num [cut,w0]).trans_le hu
  refine ⟨G.height_eq hy,?_⟩
  rw [G.qeq,G.keq,neg_neg]
  exact ⟨hv.trans_le (Coords.Z_strip (G.strip s)).1, (G.narrow hy hv.le).1⟩

theorem huge (hc : Real.cos s = 0) : 1 < |G.y s| := by
  by_contra! hn
  exact (G.inner hn hc.le).edge.1.not_gt (G.outer hn hc.ge).edge.1

end Graph
end
end Annular77.Nominal

/-! # Half-turns and the signs of the four wall contacts -/
namespace Annular77.Nominal.Graph
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (wallU wallW)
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

theorem wall_Q (hw : G.t s = -d) : G.curve.z s = Ring77.Q (G.x s) := by
  change Chart.Q (G.x s) (G.t s) = _
  rw [hw]
  rfl

theorem contact {inner b : Bool} (hs : s ∈ Icc 0 π) (ha : 1 ≤ G.reach b s)
    (he : G.Part inner (ray b s)) : Ring77.Hit inner (xor j b) (-h) (G.x (ray b s)) := by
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
end Annular77.Nominal.Graph

/-! # Cutting a half-annular circuit into two arcs and two wall intervals -/
namespace Annular77.Nominal.Graph
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h s t : ℝ}

private theorem root {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0) :
    ∃ s ∈ Ioo i j, f s = 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hij hf.continuousOn ⟨hj.le,hi.le⟩
  refine ⟨s,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne hs.1 (fun e => hi.ne' (e ▸ he))
  · exact lt_of_le_of_ne hs.2 (fun e => hj.ne (e ▸ he))

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0)
    (hu : ∀ s ∈ Ioo i j, ∀ t ∈ Ioo i j, f s = 0 → f t = 0 → s = t) :
    ∃ q ∈ Ioo i j, f q = 0 ∧ (∀ s ∈ Icc i q, 0 ≤ f s) ∧
      ∀ s ∈ Icc q j, f s ≤ 0 := by
  obtain ⟨q,hq,he⟩ := root hf hij hi hj
  refine ⟨q,hq,he,?_,?_⟩
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.1 hi hn
    have hlt := ht.2.trans_le hs.2
    exact hlt.ne (hu t ⟨ht.1,hlt.trans hq.2⟩ q hq het he)
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.2 hn hj
    have hlt := hs.1.trans_lt ht.1
    exact hlt.ne (hu q hq t ⟨hq.1.trans hlt,ht.2⟩ he het)


variable (G : Graph j h)

private theorem before (hs : s ∈ Icc 0 (π/2)) : s ∈ Icc 0 π :=
  ⟨hs.1,hs.2.trans (by linarith only [Real.pi_pos])⟩
private theorem after (hs : s ∈ Icc (π/2) π) : s ∈ Icc 0 π :=
  ⟨(by positivity : (0:ℝ) ≤ π/2).trans hs.1,hs.2⟩

private theorem before_outer {b : Bool} (hs : s ∈ Icc 0 (π/2)) (hy : G.reach b s ≤ 1) :
    G.Part false (ray b s) := by
  apply G.outer hy
  rw [cos_ray,← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.antitoneOn (before hs) (before ⟨by positivity,le_rfl⟩) hs.2

private theorem after_inner {b : Bool} (hs : s ∈ Icc (π/2) π) (hy : G.reach b s ≤ 1) :
    G.Part true (ray b s) := by
  apply G.inner hy
  rw [cos_ray,← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.antitoneOn (before ⟨by positivity,le_rfl⟩) (after hs) hs.1

structure Half (b : Bool) (s t : ℝ) : Prop where
  first : 0 < s
  mid : s < t
  last : t < π
  wall : ∀ v ∈ Icc s t, G.t (ray b v) = -d
  outer : ∀ v ∈ Icc 0 s, G.Part false (ray b v)
  inner : ∀ v ∈ Icc t π, G.Part true (ray b v)
  start : Ring77.Hit false (xor j b) (-h) (G.x (ray b s))
  stop : Ring77.Hit true (xor j b) (-h) (G.x (ray b t))

private theorem half (b : Bool) :
    ∃ s t, G.Half b s t := by
  have hu {inner : Bool} {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
      (hy : G.reach b s = 1) (hy' : G.reach b t = 1)
      (hp : G.Part inner (ray b s)) (hq : G.Part inner (ray b t)) : s = t :=
    G.inject hs ht hy hy' ((G.contact hs hy.ge hp).eq.symm.trans (G.contact ht hy'.ge hq).eq)
  obtain ⟨s,hs,hy,hp,hq⟩ := crossing (f:=fun s => 1-G.reach b s)
    (continuous_const.sub (G.reach_cont b)) (show (0:ℝ) ≤ π/2 by positivity)
    (by change 0 < 1 - G.reach b 0; rw [G.reach_zero b Real.sin_zero]; norm_num) (sub_neg.mpr (G.reach_mid b)) (by
      intro x hx y hy h₁ h₂
      have tx := Ioo_subset_Icc_self hx
      have ty := Ioo_subset_Icc_self hy
      rw [sub_eq_zero] at h₁ h₂
      exact hu (before tx) (before ty) h₁.symm h₂.symm (G.before_outer tx h₁.ge) (G.before_outer ty h₂.ge))
  obtain ⟨t,ht,hy',hr,hl⟩ := crossing (f:=fun s => G.reach b s-1)
    ((G.reach_cont b).sub continuous_const) (show π/2 ≤ π by linarith only [Real.pi_pos])
    (sub_pos.mpr (G.reach_mid b)) (by change G.reach b π - 1 < 0; rw [G.reach_zero b Real.sin_pi]; norm_num) (by
      intro x hx y hy h₁ h₂
      have tx := Ioo_subset_Icc_self hx
      have ty := Ioo_subset_Icc_self hy
      rw [sub_eq_zero] at h₁ h₂
      exact hu (after tx) (after ty) h₁ h₂ (G.after_inner tx h₁.le) (G.after_inner ty h₂.le))
  rw [sub_eq_zero] at hy hy'
  have hss := Ioo_subset_Icc_self hs
  have htt := Ioo_subset_Icc_self ht
  refine ⟨s,t,hs.1,hs.2.trans ht.1,ht.2,?_,?_,?_,
    G.contact (before hss) hy.le (G.before_outer hss hy.ge),
    G.contact (after htt) hy'.ge (G.after_inner htt hy'.le)⟩
  · intro v hv
    have hr' : 1 ≤ G.reach b v := by
      rcases le_total v (π/2) with h | h
      · exact sub_nonpos.mp (hq v ⟨hv.1,h⟩)
      · exact sub_nonneg.mp (hr v ⟨h,hv.2⟩)
    exact (G.on_wall ⟨hs.1.le.trans hv.1,hv.2.trans ht.2.le⟩ hr').1
  · exact fun v hv => G.before_outer ⟨hv.1,hv.2.trans hs.2.le⟩ (sub_nonneg.mp (hp v hv))
  · exact fun v hv => G.after_inner ⟨ht.1.le.trans hv.1,hv.2⟩ (sub_nonpos.mp (hl v hv))

structure Slices (s t u v : ℝ) : Prop where
  pos : 0 < s
  st : s < t
  tu : t < u
  uv : u < v
  top : v < 2*π
  left : ∀ x ∈ Icc s t, G.t x = -d
  right : ∀ x ∈ Icc u v, G.t x = -d
  inner : ∀ x ∈ Icc t u, G.Part true x
  outer : ∀ x ∈ Icc v (s+2*π), G.Part false x
  start : Ring77.Hit false (!j) (-h) (G.x s)
  enter : Ring77.Hit true (!j) (-h) (G.x t)
  exit : Ring77.Hit true j (-h) (G.x u)
  stop : Ring77.Hit false j (-h) (G.x v)

theorem part_shift {inner : Bool} (hp : G.Part inner s) : G.Part inner (s+2*π) := by
  have hu : G.curve.u (s+2*π) = G.curve.u s := by simp only [curve,G.x_period,G.t_period]
  have hw : G.curve.w (s+2*π) = G.curve.w s := by simp only [curve,G.x_period,G.t_period]
  refine ⟨?_,?_⟩
  · rw [hu,hw]; exact hp.level
  · rw [Peak77.Nominal.Curve.z,hu,hw]; exact hp.edge

theorem slices :
    ∃ s t u v, G.Slices s t u v := by
  obtain ⟨s,t,L⟩ := G.half true
  obtain ⟨a,b,R⟩ := G.half false
  have pa : xor j true = !j := by cases j <;> rfl
  have pb : xor j false = j := by cases j <;> rfl
  have hp : ∀ z, ray false (2*π-z) = z := fun z => sub_sub_cancel _ _
  refine ⟨s,t,2*π-b,2*π-a,L.first,L.mid,by linarith only [L.last,R.last],
    sub_lt_sub_left R.mid _,sub_lt_self _ R.first,L.wall,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [← hp z]
    apply R.wall
    constructor <;> linarith only [hz.1,hz.2]
  · intro z hz
    rcases le_total z π with h | h
    · exact L.inner z ⟨hz.1,h⟩
    rw [← hp z]
    apply R.inner
    constructor <;> linarith only [h,hz.2]
  · intro z hz
    rcases le_total z (2*π) with h | h
    · rw [← hp z]
      apply R.outer
      constructor <;> linarith only [h,hz.1]
    have ht : G.Part false (z-2*π) :=
      L.outer _ ⟨sub_nonneg.mpr h,by linarith only [hz.2]⟩
    simpa only [sub_add_cancel] using G.part_shift ht
  · simpa only [pa,ray,if_true] using L.start
  · simpa only [pa,ray,if_true] using L.stop
  · simpa only [pb,ray,Bool.false_eq_true,if_false] using R.stop
  · simpa only [pb,ray,Bool.false_eq_true,if_false] using R.start

end
end Annular77.Nominal.Graph

/-! # Existence and branch selection on both annular levels -/
namespace Ring77
open Quartic77.Fixed Set Annular77.Nominal
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j b : Bool} {F h s t u : ℝ}

def coord (p : Curve) (i : Bool) (s : ℝ) := if i then p.u s else p.w s

theorem coord_smooth (p : Curve) (i : Bool) (s : ℝ) : ContDiffAt ℝ 1 (coord p i) s := by
  cases i
  · exact p.w_smooth s
  · exact p.u_smooth s

theorem coord_wall (G : Graph j h) (i : Bool) (hs : G.t s = -Annular77.d) :
    coord G.curve i s = X i (G.x s) := by
  cases i
  · exact (G.wall_axes hs).2
  · exact (G.wall_axes hs).1

theorem coord_root (G : Graph j h) (i : Bool) (hs : G.Part b s) :
    Root b i (-h) (coord G.curve i s) (G.curve.z s) :=
  point_root i (G.curve.pos s).1 (G.curve.pos s).2 hs.level hs.edge

private theorem cover (G : Graph j h) (i : Bool) (ho : s ≤ t)
    (he : ∀ v ∈ Icc s t, G.Part b v) (hu : u ∈ uIcc (coord G.curve i s) (coord G.curve i t)) :
    Root b i (-h) u (Z b i (-h) u) ∧ Edge b (Z b i (-h) u) (k b i (-h) u) := by
  obtain ⟨v,hv,rfl⟩ := intermediate_value_uIcc
    (fun a _ => (coord_smooth G.curve i a).continuousAt.continuousWithinAt) hu
  rw [uIcc_of_le ho] at hv
  have hp := he v hv
  have hr := coord_root G i hp
  have hk : kAt (-h) (G.curve.z v) = -Aux.K (G.curve.u v) (G.curve.w v) :=
    kAt_eq (G.curve.pos v).2 hp.level
  rw [k,hr.eq,hk]
  exact ⟨hr,hp.edge⟩

private theorem from_graph (G : Graph true h) (b : Bool) :
    Hit b false (-h) (x b false (-h)) ∧ Hit b true (-h) (x b true (-h)) ∧
    ∀ i s, s ∈ interval b i (-h) → Root b i (-h) s (Z b i (-h) s) ∧
      Edge b (Z b i (-h) s) (k b i (-h) s) := by
  obtain ⟨s,t,u,v,H⟩ := G.slices
  have h₁ : Hit false false (-h) (G.x s) := H.start
  have h₂ : Hit true false (-h) (G.x t) := H.enter
  have h₃ := H.exit
  have h₄ := H.stop
  cases b
  · refine ⟨h₁.eq.symm ▸ h₁,h₄.eq.symm ▸ h₄,?_⟩
    intro i a ha
    refine cover G i (by linarith only [H.top,H.pos]) H.outer ?_
    have hs : G.t (s+2*π) = -Annular77.d := (G.t_period s).trans (H.left s ⟨le_rfl,H.st.le⟩)
    rw [coord_wall G i (H.right v ⟨H.uv.le,le_rfl⟩),coord_wall G i hs,G.x_period,
      ← h₁.eq,← h₄.eq,uIcc_comm]
    exact Icc_subset_uIcc ha
  · refine ⟨h₂.eq.symm ▸ h₂,h₃.eq.symm ▸ h₃,?_⟩
    intro i a ha
    refine cover G i H.tu.le H.inner ?_
    rw [coord_wall G i (H.left t ⟨H.st.le,le_rfl⟩),coord_wall G i (H.right u ⟨le_rfl,H.uv.le⟩),
      ← h₂.eq,← h₃.eq]
    exact Icc_subset_uIcc ha

private theorem system (b : Bool) (hf : F ∈ band) :
    Hit b false F (x b false F) ∧ Hit b true F (x b true F) ∧
    ∀ i s, s ∈ interval b i F → Root b i F s (Z b i F s) ∧ Edge b (Z b i F s) (k b i F s) := by
  have hh : -F ∈ Annular77.Scalar.strip true := by
    change 554/100 < -F ∧ -F < 30
    constructor <;> linarith only [hf.1,hf.2]
  simpa only [neg_neg] using from_graph (graph hh) b

theorem hit (b j : Bool) (hf : F ∈ band) : Hit b j F (x b j F) := by
  cases j
  · exact (system b hf).1
  · exact (system b hf).2.1

theorem axis (b i : Bool) (hf : F ∈ band) (hs : s ∈ interval b i F) :
    Root b i F s (Z b i F s) ∧ Edge b (Z b i F s) (k b i F s) :=
  (system b hf).2.2 i s hs

theorem interval_order (b i : Bool) (hf : F ∈ band) : X i (x b false F) < X i (x b true F) := by
  have ha : x b false F < 0 := (hit b false hf).side
  have hb : 0 < x b true F := (hit b true hf).side
  cases i
  · exact add_lt_add_left (mul_lt_mul_of_pos_left (ha.trans hb) Peak77.Coords.e_pos) _
  · exact sub_lt_sub_right (mul_lt_mul_of_pos_left (ha.trans hb) Peak77.Coords.c_pos) _



end
end Ring77

/-! # Integrating the one-form on either component of a negative level -/
namespace Ring77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter MeasureTheory
open Peak77.Nominal (Curve base)
open ChordForm (height wallU wallW)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F a b s t : ℝ}

def arcPot (F u w : ℝ) :=
  (u*P true (Aux.Q u w)-w*P false (Aux.Q u w))/weight F - base u w
def flux (p : Curve) (i : Bool) (s : ℝ) := P i (p.z s) * deriv (coord p i) s

theorem flux_cont (p : Curve) (i : Bool) : Continuous (flux p i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ((Low77.P_cont i).continuousAt.comp (p.z_smooth s).continuousAt).mul
    ((coord_smooth p i s).derivWithin (m:=0) (by simp)).continuousAt

theorem arcPot_cont (F : ℝ) (p : Curve) : Continuous (fun s => arcPot F (p.u s) (p.w s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hu := (p.u_smooth s).differentiableAt_one.hasDerivAt
  have hw := (p.w_smooth s).differentiableAt_one.hasDerivAt
  have hz := ChordForm.Q_deriv hu hw
  have hp := ChordForm.primitive_deriv (p.x s) hu hw (p.pos s).1.ne' (p.pos s).2.ne
  exact ((((hu.continuousAt.mul ((Low77.P_cont true).continuousAt.comp hz.continuousAt)).sub
    (hw.continuousAt.mul ((Low77.P_cont false).continuousAt.comp hz.continuousAt))).div_const _).sub
    (hp.continuousAt.sub (continuousAt_const.div hz.continuousAt (p.pos s).1.ne')))

private theorem arcPot_der (p : Curve) (he : ∀ᶠ t in 𝓝 s, height (p.u t) (p.w t) = F) :
    HasDerivAt (fun t => arcPot F (p.u t) (p.w t))
      (-p.pull s + (flux p true s-flux p false s)/weight F) s := by
  have hu := (p.u_smooth s).differentiableAt_one.hasDerivAt
  have hw := (p.w_smooth s).differentiableAt_one.hasDerivAt
  obtain ⟨hq,hk⟩ := p.pos s
  have hz := ChordForm.Q_deriv hu hw
  have hp := ChordForm.primitive_deriv (p.x s) hu hw hq.ne' hk.ne
  have h0 := (ChordForm.height_deriv hu hw hq.ne' hk.ne).unique
    ((hasDerivAt_const s F).congr_of_eventuallyEq he)
  have hr := (hasDerivAt_const s ((Data.g:ℝ)*Chart.m)).div hz hq.ne'
  have ht := hu.mul ((Low77.P_der true hq).comp s hz)
  have hf := hw.mul ((Low77.P_der false hq).comp s hz)
  apply (((ht.sub hf).div_const (weight F)).sub (hp.sub hr)).congr_deriv
  rw [h0,← power F hq,kAt_eq hk he.self_of_nhds,Low77.powers₂ hq]
  simp only [flux,show coord p true = p.u from rfl,show coord p false = p.w from rfl,
    Curve.z,Curve.pull,H,Bool.false_eq_true,if_false,if_true,ChordForm.dzCoeff,
    Function.comp_apply]
  field_simp [hq.ne',hk.ne,(Real.rpow_pos_of_pos hq (Chart.m-2)).ne']
  ring

theorem arcPot_integral (p : Curve) (ho : a ≤ b) (he : ∀ s ∈ Icc a b, height (p.u s) (p.w s) = F) :
    (∫ s in a..b, -p.pull s) = arcPot F (p.u b) (p.w b)-arcPot F (p.u a) (p.w a) -
      ((∫ s in a..b, flux p true s)-(∫ s in a..b, flux p false s))/weight F := by
  have h (i : Bool) : IntervalIntegrable (flux p i) volume a b := (flux_cont p i).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun s => (flux p true s-flux p false s)/weight F) volume a b :=
    ((h true).sub (h false)).div_const _
  have hp : IntervalIntegrable (fun s => -p.pull s) volume a b := p.pull_cont.neg.intervalIntegrable _ _
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ho (arcPot_cont F p).continuousOn
    (fun s hs => arcPot_der p (Filter.mem_of_superset (Icc_mem_nhds hs.1 hs.2) he)) (hp.add hd)
  rw [intervalIntegral.integral_add hp hd,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (h true) (h false)] at hh
  linarith only [hh]

theorem Hit.combine {inner j : Bool} (ht : Hit inner j F t) :
    wallPot t + arcPot F (wallU t) (wallW t) = cut t-(Q t)^(Chart.m-1:ℝ)*core t/weight F := by
  have hb : Low77.adjust t - base (wallU t) (wallW t) = -Late77.B t/K t := by
    unfold Low77.adjust base Late77.B
    change _ - (ChordForm.E (Q t) _ _ / (Q t*K t) - (Data.g:ℝ)*Chart.m/Q t) = _
    field_simp [ht.pos.ne',ht.neg.ne,Chart.m_pos.ne']
    ring
  have he : weight F*(Low77.adjust t - base (wallU t) (wallW t)) = (Q t)^Chart.m*Late77.B t := by
    rw [hb,← ht.power]
    field_simp [ht.neg.ne]
  unfold wallPot arcPot
  change _ + ((wallU t*P true (Q t)-wallW t*P false (Q t))/weight F - _) = _
  field_simp [(Low77.weight_pos F).ne']
  linear_combination he - Low77.endpoint_core ht.pos

end
end Ring77

/-! # Integrating the axis masses in both directions -/
namespace Annular77.Nominal.Graph
open Quartic77.Fixed Set MeasureTheory
open Ring77 (axisMass coord coord_smooth coord_root coord_wall flux arcPot wallPot Hit)
noncomputable section
set_option autoImplicit false
variable {j b r : Bool} {h s t : ℝ} (G : Graph j h)

private theorem substitute (i : Bool) (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v) :
    (∫ v in s..t, flux G.curve i v) =
      ∫ w in coord G.curve i s..coord G.curve i t, Ring77.P i (Ring77.Z b i (-h) w) := by
  have hc : ContinuousOn (fun w => Ring77.P i (Ring77.Z b i (-h) w))
      (coord G.curve i '' uIcc s t) := by
    rw [uIcc_of_le ho]
    rintro _ ⟨x,hx,rfl⟩
    exact ((Low77.P_cont i).continuousAt.comp
      ((coord_root G i (hp x hx)).smooth.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  have hd := coord_smooth G.curve i
  rw [← intervalIntegral.integral_comp_mul_deriv'
    (fun s _ => (hd s).differentiableAt_one.hasDerivAt)
    (fun s _ => ((hd s).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt) hc]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ho]
  intro z hz
  change _ = Ring77.P i (Ring77.Z b i (-h) (coord G.curve i z)) * _
  rw [(coord_root G i (hp z hz)).eq]
  rfl

private theorem oriented (i : Bool) (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v)
    (hw : G.t s = -d) (hw' : G.t t = -d)
    (hs : Hit b (!r) (-h) (G.x s)) (ht : Hit b r (-h) (G.x t)) :
    (∫ v in s..t, flux G.curve i v) = sgn r *
      axisMass b (fun i f z => Ring77.P i (Ring77.Z b i f z)) i (-h) := by
  rw [G.substitute i ho hp,coord_wall G i hw,coord_wall G i hw',← hs.eq,← ht.eq]
  cases r
  · change (∫ w in Ring77.X i (Ring77.x b true (-h))..Ring77.X i (Ring77.x b false (-h)),
      Ring77.P i (Ring77.Z b i (-h) w)) = (-1)*_
    rw [neg_one_mul,intervalIntegral.integral_symm]
    rfl
  · rw [show sgn true = 1 from rfl,one_mul]
    rfl

private theorem endpoints (hw : G.t s = -d) (hs : Hit b r (-h) (G.x s)) :
    wallPot (G.x s) + arcPot (-h) (G.curve.u s) (G.curve.w s) =
      Ring77.cut (Ring77.x b r (-h)) -
      (Ring77.Q (Ring77.x b r (-h)))^(Chart.m-1:ℝ)*Ring77.core (Ring77.x b r (-h))/Ring77.weight (-h) := by
  rw [(G.wall_axes hw).1,(G.wall_axes hw).2,hs.eq]
  exact hs.combine

theorem pass (ho : s ≤ t) (hp : ∀ v ∈ Icc s t, G.Part b v)
    (hw : G.t s = -d) (hw' : G.t t = -d)
    (hs : Hit b (!r) (-h) (G.x s)) (ht : Hit b r (-h) (G.x t)) :
    (∫ v in s..t, -G.curve.pull v) + wallPot (G.x t) - wallPot (G.x s) =
      sgn r * Ring77.piece b (-h) := by
  rw [Ring77.arcPot_integral G.curve ho (fun v hv => (hp v hv).level),
    G.oriented true ho hp hw hw' hs ht,G.oriented false ho hp hw hw' hs ht]
  have hl := G.endpoints hw hs
  have hr := G.endpoints hw' ht
  unfold Ring77.piece Ring77.E Ring77.diff Ring77.mass
  cases r <;> simp only [sgn,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] at hl hr ⊢ <;>
    linear_combination hr-hl

theorem wall (ho : s ≤ t) (hw : ∀ v ∈ Icc s t, G.t v = -d) :
    (∫ v in s..t, -G.curve.pull v) = wallPot (G.x s) - wallPot (G.x t) :=
  Ring77.wallPot_integral G.curve ho (fun v hv => G.wall_axes (hw v hv))

end
end Annular77.Nominal.Graph

/-! # The two wall intervals close the outer and inner arcs -/
namespace Annular77.Nominal.Graph
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ} (G : Graph j h)

private theorem periodic_deriv {f : ℝ → ℝ} (hp : Periodic f (2*π))
    (hf : ∀ s, DifferentiableAt ℝ f s) : Periodic (deriv f) (2*π) := by
  intro s
  have hd := (hf (s+2*π)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const (2*π))
  have hh : f =ᶠ[𝓝 s] (fun t => f (t+2*π)) := Filter.Eventually.of_forall (fun t => (hp t).symm)
  simpa only [mul_one] using (hd.congr_of_eventuallyEq hh).deriv.symm

theorem period_pull : Periodic (fun s => -G.curve.pull s) (2*π) := by
  have hu : Periodic G.curve.u (2*π) := by intro s; simp only [curve,G.x_period,G.t_period]
  have hw : Periodic G.curve.w (2*π) := by intro s; simp only [curve,G.x_period,G.t_period]
  have hdu := periodic_deriv hu (fun s => (G.curve.u_smooth s).differentiableAt_one)
  have hdw := periodic_deriv hw (fun s => (G.curve.w_smooth s).differentiableAt_one)
  have hx : Periodic G.curve.x (2*π) := G.x_period
  intro s
  simp only [Peak77.Nominal.Curve.pull,hx s,hu s,hw s,hdu s,hdw s]

theorem integral : (∫ s in 0..2*π, -G.curve.pull s) = test j h := by
  obtain ⟨s,t,u,v,H⟩ := G.slices
  have hint (a b : ℝ) : IntervalIntegrable (fun s => -G.curve.pull s) volume a b :=
    G.curve.pull_cont.neg.intervalIntegrable _ _
  have he := G.period_pull.intervalIntegral_add_eq 0 s
  rw [zero_add] at he
  rw [he,← intervalIntegral.integral_add_adjacent_intervals (hint s t) (hint t (s+2*π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint t u) (hint u (s+2*π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hint u v) (hint v (s+2*π)),
    G.wall H.st.le H.left,G.wall H.uv.le H.right]
  have hs : G.t (s+2*π) = -d := (G.t_period s).trans (H.left s ⟨le_rfl,H.st.le⟩)
  have hi := G.pass H.tu.le H.inner (H.left t ⟨H.st.le,le_rfl⟩) (H.right u ⟨le_rfl,H.uv.le⟩) H.enter H.exit
  have ho := G.pass (r:=!j) (by linarith only [H.top,H.pos]) H.outer
    (H.right v ⟨H.uv.le,le_rfl⟩) hs (by simpa using H.stop) (by rw [G.x_period]; exact H.start)
  rw [G.x_period] at ho
  cases j <;> simp only [Bool.not_false,Bool.not_true,sgn,Bool.false_eq_true,if_false,if_true,
    test,Ring77.test] at hi ho ⊢ <;> linarith only [hi,ho]


end
end Annular77.Nominal.Graph

/-! # The annular period equals the signed difference of level integrals -/
namespace Annular77.Nominal
open Quartic77.Fixed Set Filter
open Quartic77.Fixed.Dyadic.ChordForm (psi)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h : ℝ}

private theorem pull (v u α β : ℝ) :
    theta false (xCoord j v u) (yCoord j v u)
      (d1 (xCoord j) v u*α+d2 (xCoord j) v u*β)
      (d1 (yCoord j) v u*α+d2 (yCoord j) v u*β) =
      P j false v u*α + T j false v u*β := by
  simp only [P,T,theta,Bool.false_eq_true,if_false]
  have hu (a b c d : ℝ) : Aux.U (a*α+b*β) (c*α+d*β) = α*Aux.U a c + β*Aux.U b d := by
    unfold Aux.U; ring
  have hw (a b c d : ℝ) : Aux.W (a*α+b*β) (c*α+d*β) = α*Aux.W a c + β*Aux.W b d := by
    unfold Aux.W; ring
  rw [hu,hw,Cap77.psi_linear]
  ring

theorem Graph.pull_eq (G : Graph j h) (s : ℝ) :
    G.curve.pull s = rad j false s (G.r s)*deriv G.r s + ang j false s (G.r s) := by
  have hr := (G.smooth s).differentiableAt_one.hasDerivAt
  have hv : HasDerivAt G.v (G.r s*Real.sin s-Real.cos s*deriv G.r s) s := by
    apply ((hr.mul (Real.hasDerivAt_cos s)).const_sub w0).congr_deriv
    ring
  have hu : HasDerivAt G.u (Xs j false s (G.r s)+Xr j false s (G.r s)*deriv G.r s) s := by
    apply ((Fan.der false (G.y s)).comp s (hr.mul (Real.hasDerivAt_sin s))).congr_deriv
    unfold Xs Xr Graph.y
    ring
  have hx := along ((Physical.x_smooth (G.tile_at s)).differentiableAt (by norm_num)) hv hu
  have hy := along ((Physical.y_smooth (G.tile_at s)).differentiableAt (by norm_num)) hv hu
  have hX : HasDerivAt G.curve.u (Aux.U (deriv G.x s) (deriv G.t s)) s :=
    (hx.differentiableAt.hasDerivAt.const_mul c).sub (hy.differentiableAt.hasDerivAt.const_mul e)
  have hY : HasDerivAt G.curve.w (Aux.W (deriv G.x s) (deriv G.t s)) s :=
    (hx.differentiableAt.hasDerivAt.const_mul e).add (hy.differentiableAt.hasDerivAt.const_mul c)
  unfold Peak77.Nominal.Curve.pull
  rw [hX.deriv,hY.deriv]
  change theta false (G.x s) (G.t s) (deriv G.x s) (deriv G.t s) = _
  have hh := hx.deriv
  have ht := hy.deriv
  change deriv G.x s = _ at hh
  change deriv G.t s = _ at ht
  rw [hh,ht,Graph.x,Graph.t,pull]
  unfold rad ang Graph.v Graph.u Graph.y X
  ring

private theorem H_curve (hh : h ∈ Scalar.strip j) (s : ℝ) :
    H j false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  rfl

theorem period (hh : h ∈ Scalar.strip j) : (∫ s in 0..2*π, H j false s h) = test j h := by
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).integral

theorem slope (hh : h ∈ Scalar.strip j) :
    deriv (fun t => ∫ s in 0..2*π, H j false s t) h = deriv (test j) h := by
  have he : (fun t => ∫ s in 0..2*π, H j false s t) =ᶠ[𝓝 h] test j :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hh) (fun _ hx => period hx)
  exact he.deriv_eq


end
end Annular77.Nominal
