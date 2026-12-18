import Quartic77.Exterior.PeakNominal
import Quartic77.Exterior.Wall
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- Adapted from Quartic75.Exterior PKData, PKGeomBase, PKGeometry, PKHeight, PKContactBase, PKChange, PKAnchorBase, PKInitial. -/

/-!
# Cubic parametrization of the exterior peaks

The parameter is the logarithm of the absolute value of K at
the turn with largest Q. The cubic in s runs between the two
turns and has a stationary point at each one.
-/
namespace PK77
noncomputable section
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (delta H₁ H₂)
set_option autoImplicit false

abbrev q := Peak77.q
abbrev p := Peak77.p
abbrev Q := Quartic77.Fixed.Dyadic.Contact.Q
abbrev K := Quartic77.Fixed.Dyadic.Contact.K
abbrev tau := Real.exp
def b (l : ℝ) := (q-1-tau l)/q
def F (l : ℝ) := Real.log (b l)+l/Chart.m
def h (l : ℝ) := Peak77.F0-F l
def a (l : ℝ) := (Peak77.Nominal.turns (F l)).1
def kappa (l : ℝ) := q*(1-a l)-1
def x (i : Bool) (l : ℝ) := if i then (Peak77.Nominal.contacts (F l)).2
  else (Peak77.Nominal.contacts (F l)).1

def H (s : ℝ) := s^2*(3-2*s)
def t (s : ℝ) := s*(1-s)
def zz (b a s : ℝ) := b-(b-a)*H s
def z (l s : ℝ) := zz (b l) (a l) s
def y (i : Bool) (l : ℝ) := Classical.epsilon
  (fun s : ℝ => s ∈ Set.Icc 0 1 ∧ z l s = Q (x i l))
def den (x : ℝ) := Q x*Late77.K' x+Chart.m*K x*Late77.Q' x

structure Good (l : ℝ) : Prop where
  turns : Peak77.Nominal.Turns (F l) (a l) (b l)
  contacts : Peak77.Nominal.Contacts (F l) (x false l) (x true l)
  scale : tau l < 7/10000
  turn : 9046/10000 < b l ∧ b l < 905/1000
  low : 82/100 < a l ∧ a l < 90385/100000
  kleft : 9/1000 < kappa l ∧ kappa l < 13/10
  left : -25/100 < x false l ∧ x false l < -1248/10000
  right : -1246/10000 < x true l ∧ x true l < -123/1000
  dl : den (x false l) < -1/10
  dr : 1/10 < den (x true l)
  lower : 4/100 < y true l
  order : y true l < y false l
  upper : y false l < 97/100
  marks : ∀ i, z l (y i l) = Q (x i l)

def JJ (b a s : ℝ) := Real.exp (Chart.m*(Real.log (zz b a s)-Real.log b))
def J (l s : ℝ) := JJ (b l) (a l) s
def k (l s : ℝ) := tau l / J l s
def D (l s : ℝ) := q*(1-z l s)-1-k l s
def U (l s : ℝ) := Real.sqrt (D l s / delta)
def W (l s : ℝ) := Real.sqrt ((1-p+p*z l s+k l s)/delta)

def weight (l s : ℝ) := 6*(b l-a l)*t s * J l s / (z l s)^2
def uTerm (l s : ℝ) := weight l s * H₂ (z l s) * U l s
def wTerm (l s : ℝ) := weight l s * H₁ (z l s) * W l s
def density (sym : Bool) (l s : ℝ) := if sym then 2*uTerm l s else uTerm l s+wTerm l s

def whole (l : ℝ) := ∫ s in (0:ℝ)..1, density true l s
def patch (l : ℝ) := ∫ s in y true l..y false l, (wTerm l s-uTerm l s)
def arc (full : Bool) (l : ℝ) := if full then -whole l else whole l+patch l
def wall (l : ℝ) := tau l*(∫ x in x false l..x true l, Late77.R x) +
  J l (y true l)*Late77.B (x true l)-J l (y false l)*Late77.B (x false l)
def N (full : Bool) (l : ℝ) := tau l*Peak77.Nominal.test full (h l)

theorem tau_pos (l : ℝ) : 0 < tau l := Real.exp_pos _
theorem J_pos (l s : ℝ) : 0 < J l s := Real.exp_pos _
theorem k_pos (l s : ℝ) : 0 < k l s := div_pos (tau_pos l) (J_pos l s)
theorem qb (l : ℝ) : q*(1-b l)-1 = tau l := by
  unfold b
  have hq : q ≠ 0 := ne_of_gt (by linarith only [Peak77.q_bounds.1])
  field_simp
  ring

end
end PK77

/-! # Interpolation of Q between the turning points -/
namespace PK77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem H_der (s : ℝ) : HasDerivAt H (6*t s) s := by
  apply (((hasDerivAt_id' s).pow 2).mul (((hasDerivAt_id' s).const_mul 2).const_sub 3)).congr_deriv
  norm_num [t]
  ring

theorem H_mono : StrictMonoOn H I := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold H; fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(H_der _).deriv]
  exact mul_pos (by norm_num) (mul_pos hx.1 (sub_pos.mpr hx.2))

theorem t_nn (hs : s ∈ I) : 0 ≤ t s := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
theorem t_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < t s := mul_pos hs.1 (sub_pos.mpr hs.2)
theorem t_bound (s : ℝ) : t s ≤ 1/4 := by unfold t; nlinarith only [sq_nonneg (s-1/2)]

theorem H_range (hs : s ∈ I) : s^2 ≤ H s ∧ (1-s)^2 ≤ 1-H s := by
  unfold H
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg s)]
  · linarith only [mul_nonneg hs.1 (sq_nonneg (1-s))]

theorem H_mem (hs : s ∈ I) : H s ∈ I := by
  obtain ⟨hl,hu⟩ := H_range hs
  exact ⟨(sq_nonneg _).trans hl,sub_nonneg.mp ((sq_nonneg _).trans hu)⟩

theorem zz_zero (b a : ℝ) : zz b a 0 = b := by unfold zz H; ring
theorem zz_one (b a : ℝ) : zz b a 1 = a := by unfold zz H; ring
theorem z_zero (l : ℝ) : z l 0 = b l := zz_zero _ _
theorem z_one (l : ℝ) : z l 1 = a l := zz_one _ _

theorem zz_der (b a s : ℝ) : HasDerivAt (zz b a) (-6*(b-a)*t s) s := by
  apply (((H_der s).const_mul (b-a)).const_sub b).congr_deriv
  ring

theorem z_der (l s : ℝ) : HasDerivAt (z l) (-6*(b l-a l)*t s) s := zz_der _ _ s

theorem zz_anti {b a : ℝ} (h : a < b) : StrictAntiOn (zz b a) I :=
  fun _ hi _ hj hij => sub_lt_sub_left (mul_lt_mul_of_pos_left
    (H_mono hi hj hij) (sub_pos.mpr h)) _

theorem zz_mem {b a : ℝ} (h : a ≤ b) (hs : s ∈ I) : zz b a s ∈ Icc a b := by
  obtain ⟨hl,hu⟩ := H_mem hs
  unfold zz
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)],
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr h) hl)⟩

theorem JJ_pos (b a s : ℝ) : 0 < JJ b a s := Real.exp_pos _
theorem JJ_zero (b a : ℝ) : JJ b a 0 = 1 := by simp [JJ,zz_zero]
theorem J_zero (l : ℝ) : J l 0 = 1 := JJ_zero _ _

theorem JJ_anti {b a : ℝ} (ha : 0 < a) (hb : a < b) : AntitoneOn (JJ b a) I := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log
    (ha.trans_le (zz_mem hb.le hy).1) ((zz_anti hb).antitoneOn hx hy hxy)) _) Chart.m_pos.le

theorem JJ_der {b a s : ℝ} (hz : 0 < zz b a s) :
    HasDerivAt (JJ b a) (-6*Chart.m*(b-a)*t s*JJ b a s/zz b a s) s := by
  apply (((((zz_der b a s).log hz.ne').sub_const (Real.log b)).const_mul Chart.m).exp).congr_deriv
  unfold JJ
  ring

theorem kAt_eq (l s : ℝ) : Peak77.Nominal.kAt (F l) (z l s) = k l s := by
  unfold Peak77.Nominal.kAt k J JJ F z tau
  rw [← Real.exp_sub]
  congr 1
  field_simp [Chart.m_pos.ne']
  ring

namespace Good

theorem y_size (ht : Good l) (i : Bool) : 4/100 < y i l ∧ y i l < 97/100 := by
  cases i
  · exact ⟨ht.lower.trans ht.order,ht.upper⟩
  · exact ⟨ht.lower,ht.order.trans ht.upper⟩

theorem y_mem (ht : Good l) (i : Bool) : y i l ∈ I := by
  obtain ⟨hl,hu⟩ := ht.y_size i
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem z_mem (ht : Good l) (hs : s ∈ I) : z l s ∈ Icc (a l) (b l) :=
  zz_mem ht.turns.order.le hs

theorem z_bounds (ht : Good l) (hs : s ∈ I) : 82/100 < z l s ∧ z l s < 905/1000 :=
  ⟨ht.low.1.trans_le (ht.z_mem hs).1,(ht.z_mem hs).2.trans_lt ht.turn.2⟩

theorem z_pos (ht : Good l) (hs : s ∈ I) : 0 < z l s := ht.turns.pos.trans_le (ht.z_mem hs).1

theorem J_anti (ht : Good l) : AntitoneOn (J l) I := JJ_anti ht.turns.pos ht.turns.order

theorem J_le_one (ht : Good l) (hs : s ∈ I) : J l s ≤ 1 := by
  rw [← J_zero l]
  exact ht.J_anti (by norm_num) hs hs.1

theorem k_end (ht : Good l) (i : Bool) : k l (y i l) = -K (x i l) := by
  have he : Real.log (Q (x i l)) + Real.log (K (x i l))/Chart.m = F l := by
    cases i
    · exact ht.contacts.lo
    · exact ht.contacts.hi
  have hn : K (x i l) < 0 := by
    cases i
    · exact ht.contacts.left.2
    · exact ht.contacts.right.2
  rw [← kAt_eq, ht.marks, Peak77.Nominal.kAt, ← he, add_sub_cancel_left,
    mul_div_cancel₀ _ Chart.m_pos.ne',← Real.log_neg_eq_log,Real.exp_log (neg_pos.mpr hn)]

theorem k_one (ht : Good l) : k l 1 = kappa l := by
  rw [← kAt_eq,z_one,← ht.turns.lo]
  rfl

theorem k_mem (ht : Good l) (hs : s ∈ I) : tau l ≤ k l s ∧ k l s ≤ kappa l := by
  constructor
  · exact (le_div_iff₀ (J_pos _ _)).mpr (mul_le_of_le_one_right (tau_pos _).le (ht.J_le_one hs))
  · rw [← ht.k_one]
    exact div_le_div_of_nonneg_left (tau_pos _).le (J_pos _ _) (ht.J_anti hs (by norm_num) hs.2)

theorem k_bound (ht : Good l) (hs : s ∈ I) : k l s ≤ 13/10 :=
  (ht.k_mem hs).2.trans ht.kleft.2.le

end Good
end
end PK77

/-!
# A uniform lower bound for the radical at the two turns

The square root of k is convex in Q. The difference between the
chord of k and k itself dominates the variance of the two endpoint
square roots with weights H and 1-H.
-/
namespace PK77
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem delta_range : 9 < delta ∧ delta < 12 := by
  unfold delta
  constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2,Chart.q_bounds.1,Chart.q_bounds.2]

private def root (F z : ℝ) := Real.exp (Chart.m/2*(F-Real.log z))
private theorem root_pos (F z : ℝ) : 0 < root F z := Real.exp_pos _

private theorem root_sq (F z : ℝ) : root F z ^ 2 = Peak77.Nominal.kAt F z := by
  unfold root Peak77.Nominal.kAt
  rw [pow_two,← Real.exp_add]
  congr 1
  ring

private theorem root_chord {a b r : ℝ} (F : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : r ∈ I) :
    root F (r*a+(1-r)*b) ≤ r*root F a+(1-r)*root F b := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 ha hb hr.1 (sub_nonneg.mpr hr.2) (by ring)
  simp only [smul_eq_mul] at h
  have hn := mul_le_mul_of_nonneg_left h (show 0 ≤ Chart.m/2 by linarith only [Chart.m_pos])
  let x := Chart.m/2*(F-Real.log a)
  let y := Chart.m/2*(F-Real.log b)
  have he : Chart.m/2*(F-Real.log (r*a+(1-r)*b)) ≤ r*x+(1-r)*y := by
    unfold x y
    linarith only [hn]
  exact (Real.exp_le_exp.mpr he).trans
    (convexOn_exp.2 (mem_univ x) (mem_univ y) hr.1 (sub_nonneg.mpr hr.2) (by ring))

namespace Good

theorem D_lower (ht : Good l) (hs : s ∈ I) : 4/1000 * (t s)^2 ≤ D l s := by
  let r := H s
  let A := root (F l) (a l)
  let B := root (F l) (b l)
  have hm : r ∈ I := H_mem hs
  have hA : A^2 = kappa l := by unfold A; rw [root_sq,← ht.turns.lo]; rfl
  have hB : B^2 = tau l := by unfold B; rw [root_sq,← ht.turns.hi,qb]
  have hC : 94/1000 < A := by nlinarith only [hA,ht.kleft.1,show 0 < A from root_pos _ _]
  have hD : B < 27/1000 := by nlinarith only [hB,ht.scale]
  have hE : 4/1000 ≤ (A-B)^2 := by nlinarith only [hC,hD]
  have ht2 : (t s)^2 ≤ r*(1-r) := by
    rw [t,mul_pow]
    exact mul_le_mul (H_range hs).1 (H_range hs).2 (sq_nonneg _) hm.1
  have hz : z l s = r*a l+(1-r)*b l := by unfold z zz r; ring
  have hF := root_chord (F l) ht.turns.pos (ht.turns.pos.trans ht.turns.order) hm
  rw [← hz] at hF
  have hG := pow_le_pow_left₀ (root_pos _ _).le hF 2
  rw [root_sq,kAt_eq] at hG
  have hlin : q*(1-z l s)-1 = r*A^2+(1-r)*B^2 := by
    rw [hA,hB,← qb,hz,kappa]
    ring
  calc
    _ ≤ (A-B)^2*(r*(1-r)) := mul_le_mul hE ht2 (sq_nonneg _) (sq_nonneg _)
    _ = r*A^2+(1-r)*B^2 - (r*A+(1-r)*B)^2 := by ring
    _ ≤ _ := by rw [D,hlin]; exact sub_le_sub_left hG _

theorem D_nonneg (ht : Good l) (hs : s ∈ I) : 0 ≤ D l s :=
  (mul_nonneg (by norm_num) (sq_nonneg _)).trans (ht.D_lower hs)

theorem U_sq (ht : Good l) (hs : s ∈ I) : (U l s)^2 = D l s / delta :=
  Real.sq_sqrt (div_nonneg (ht.D_nonneg hs) delta_pos.le)

theorem W_rad (ht : Good l) (hs : s ∈ I) :
    1/2 ≤ 1-p+p*z l s+k l s ∧ 1-p+p*z l s+k l s ≤ 3 := by
  have hp : 0 ≤ p := by linarith only [Peak77.p_bounds.1]
  obtain ⟨ha,hb⟩ := ht.z_bounds hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha.le hp,Peak77.p_bounds.2,k_pos l s]
  · linarith only [mul_le_mul_of_nonneg_left hb.le hp,hp,ht.k_bound hs]

theorem W_sq (ht : Good l) (hs : s ∈ I) : (W l s)^2 = (1-p+p*z l s+k l s)/delta :=
  Real.sq_sqrt (div_nonneg (le_trans (by norm_num) (ht.W_rad hs).1) delta_pos.le)

theorem W_bounds (ht : Good l) (hs : s ∈ I) : 1/10 ≤ W l s ∧ W l s ≤ 1 := by
  have hw : 0 ≤ W l s := Real.sqrt_nonneg _
  obtain ⟨hl,hu⟩ := ht.W_rad hs
  constructor
  · rw [← sq_le_sq₀ (by norm_num) hw,ht.W_sq hs,le_div_iff₀ delta_pos]
    linarith only [hl,delta_range.2]
  · rw [← sq_le_sq₀ hw (by norm_num),ht.W_sq hs,div_le_iff₀ delta_pos]
    linarith only [hu,delta_range.1]

theorem U_lower (ht : Good l) (hs : s ∈ I) : 1/100*t s ≤ U l s := by
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (t_nn hs)) (Real.sqrt_nonneg _)).mp
  change _ ≤ U l s ^ 2
  rw [ht.U_sq hs,le_div_iff₀ delta_pos]
  linarith only [ht.D_lower hs,mul_le_mul_of_nonneg_left delta_range.2.le (sq_nonneg (t s)),sq_nonneg (t s)]

theorem U_upper (ht : Good l) (hs : s ∈ I) : U l s ≤ 1 := by
  have hq : 0 ≤ q := by linarith only [Peak77.q_bounds.1]
  have hd : D l s ≤ kappa l := by
    unfold D kappa
    linarith only [mul_le_mul_of_nonneg_left (ht.z_mem hs).1 hq,k_pos l s]
  apply (sq_le_sq₀ (show 0 ≤ U l s from Real.sqrt_nonneg _) (by norm_num)).mp
  rw [ht.U_sq hs,div_le_iff₀ delta_pos]
  linarith only [hd,ht.kleft.2,delta_range.1]


end Good
end
end PK77

/-! # Monotonicity of the peak height at the large-Q turn -/
namespace PK77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {l : ℝ}

theorem b_der (l : ℝ) : HasDerivAt b (-tau l/q) l :=
  ((Real.hasDerivAt_exp l).const_sub (q-1)).div_const q

theorem F_der (hb : 0 < b l) : HasDerivAt F (1/Chart.m - tau l/(q*b l)) l := by
  apply (((b_der l).log hb.ne').add ((hasDerivAt_id' l).div_const Chart.m)).congr_deriv
  ring

theorem h_der (hb : 0 < b l) : HasDerivAt h (-(1/Chart.m - tau l/(q*b l))) l :=
  (F_der hb).const_sub Peak77.F0

theorem b_pos_of_scale (ht : tau l < 7/10000) : 0 < b l := by
  apply div_pos _ Peak77.Coords.q_pos
  linarith only [ht,Peak77.q_bounds.1]

theorem rate_bounds (ht : tau l < 7/10000) :
    1/4000 < 1/Chart.m - tau l/(q*b l) ∧ 1/Chart.m - tau l/(q*b l) ≤ 1 := by
  have hq : 9 ≤ q*b l := by linarith only [qb l,ht,Peak77.q_bounds.1]
  have hp : 0 < q*b l := lt_of_lt_of_le (by norm_num) hq
  have hs := div_le_div₀ (show (0:ℝ) ≤ 7/10000 by positivity) ht.le (by norm_num) hq
  have ha := one_div_le_one_div_of_le Chart.m_pos Chart.m_bounds.2.le
  have hb := one_div_le_one_div_of_le (show (0:ℝ)<2788 by positivity) Chart.m_bounds.1.le
  constructor <;> linarith only [ha,hb,hs,div_pos (tau_pos l) hp]

theorem h_anti : StrictAntiOn h {l | tau l < 7/10000} := by
  intro x _ y hy hxy
  have hr {s} (hs : s ∈ Icc x y) : tau s < 7/10000 :=
    (Real.exp_le_exp.mpr hs.2).trans_lt hy
  have hh : StrictAntiOn h (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hs => (h_der (b_pos_of_scale (hr hs))).continuousAt.continuousWithinAt)
    intro s hs
    have ht := hr (interior_subset hs)
    rw [(h_der (b_pos_of_scale ht)).deriv]
    linarith only [(rate_bounds ht).1]
  exact hh ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

theorem Good.h_slope (ht : Good l) : |deriv h l| ≤ 1 := by
  rw [(h_der (b_pos_of_scale ht.scale)).deriv,abs_neg,
    abs_of_pos (lt_trans (by positivity) (rate_bounds ht.scale).1)]
  exact (rate_bounds ht.scale).2

end
end PK77

/-! # Local branches of the peak wall contacts and the two turns -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Filter
open scoped Topology
set_option autoImplicit false
variable {l u : ℝ}

theorem Good.wall_data (ht : Good l) (i : Bool) :
    0 < Q (x i l) ∧ K (x i l) < 0 ∧ Contact.height (x i l) = F l := by
  cases i
  · exact ⟨ht.contacts.left.1,ht.contacts.left.2,ht.contacts.lo⟩
  · exact ⟨ht.contacts.right.1,ht.contacts.right.2,ht.contacts.hi⟩

theorem Good.den_size (ht : Good l) (i : Bool) : 1/10 ≤ |den (x i l)| := by
  cases i
  · linarith only [ht.dl,neg_le_abs (den (x false l))]
  · exact ht.dr.le.trans (le_abs_self _)

theorem Good.den_ne (ht : Good l) (i : Bool) : den (x i l) ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by norm_num) (ht.den_size i))

namespace Move
open Late77.Wall (qd kd)
local notation "m" => Chart.m

theorem inverse {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f u) (hn : deriv f u ≠ 0)
    (hg : DifferentiableAt ℝ g l) (he : f u = g l) :
    ∃ j : ℝ → ℝ, j l = u ∧ DifferentiableAt ℝ j l ∧ ∀ᶠ z in 𝓝 l, f (j z) = g z := by
  have hd := hf.hasStrictDerivAt (by norm_num)
  let j := hd.localInverse _ _ _ hn
  have ha : j (g l) = u := by rw [← he]; exact (hd.eventually_left_inverse hn).self_of_nhds
  have hb := (hd.to_localInverse hn).hasDerivAt.differentiableAt
  have hc := hd.eventually_right_inverse hn
  rw [he] at hb hc
  exact ⟨j ∘ g,ha,hb.comp l hg,hg.continuousAt.eventually hc⟩

theorem wall_der (hq : 0 < Q u) (hk : K u < 0) :
    HasDerivAt Contact.height (den u / (m*Q u*K u)) u := by
  apply (((qd u).log hq.ne').add (((kd u).log hk.ne).div_const m)).congr_deriv
  unfold den
  field_simp [Chart.m_pos.ne',show Late77.Q u ≠ 0 from hq.ne',
    show Late77.K u ≠ 0 from hk.ne,hq.ne',hk.ne]
  ring

private theorem wall_smooth (hq : 0 < Q u) (hk : K u < 0) :
    ContDiffAt ℝ 1 Contact.height u := by
  have hqc : ContDiffAt ℝ 1 Q u := by
    unfold Q Contact.Q Chart.Q Aux.Q Aux.U Aux.W
    fun_prop
  have hkc : ContDiffAt ℝ 1 K u := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W
    fun_prop
  exact (hqc.log hq.ne').add ((hkc.log hk.ne).div_const m)

private theorem branch (ht : Good l) (i : Bool) :
    ∃ g : ℝ → ℝ, g l = x i l ∧ DifferentiableAt ℝ g l ∧
      ∀ᶠ z in 𝓝 l, (0 < Q (g z) ∧ K (g z) < 0) ∧ Contact.height (g z) = F z := by
  obtain ⟨hq,hk,he⟩ := ht.wall_data i
  have hn : deriv Contact.height (x i l) ≠ 0 := by
    rw [(wall_der hq hk).deriv]
    exact div_ne_zero (ht.den_ne i) (mul_ne_zero (mul_ne_zero Chart.m_pos.ne' hq.ne') hk.ne)
  obtain ⟨g,ha,hb,hc⟩ := inverse (wall_smooth hq hk) hn
    (F_der (b_pos_of_scale ht.scale)).differentiableAt he
  refine ⟨g,ha,hb,?_⟩
  have h1 := (qd (g l)).continuousAt.comp hb.continuousAt
  have h2 := (kd (g l)).continuousAt.comp hb.continuousAt
  rw [← ha] at hq hk
  filter_upwards [hc,h1.eventually (lt_mem_nhds hq),h2.eventually (gt_mem_nhds hk)] with z hz h3 h4
  exact ⟨⟨h3,h4⟩,hz⟩

theorem both (ht : Good l) :
    (∀ i, DifferentiableAt ℝ (x i) l) ∧
    (∀ᶠ z in 𝓝 l, Peak77.Nominal.Contacts (F z) (x false z) (x true z)) := by
  obtain ⟨v,hv,dv,pv⟩ := branch ht false
  obtain ⟨w,hw,dw,pw⟩ := branch ht true
  have ha : v l < w l := by rw [hv,hw]; exact ht.contacts.order
  have hb : w l < 0 := hw ▸ ht.contacts.neg
  have hs : ∀ᶠ z in 𝓝 l, x false z = v z ∧ x true z = w z ∧
      Peak77.Nominal.Contacts (F z) (x false z) (x true z) := by
    filter_upwards [pv,pw,dv.continuousAt.eventually_lt dw.continuousAt ha,
      dw.continuousAt.eventually (gt_mem_nhds hb)] with z h1 h2 h3 h4
    have hc : Peak77.Nominal.Contacts (F z) (v z) (w z) :=
      ⟨h3,h4,h1.1,h2.1,h1.2,h2.2⟩
    have h5 : x false z = v z := congrArg Prod.fst hc.eq
    have h6 : x true z = w z := congrArg Prod.snd hc.eq
    exact ⟨h5,h6,by rwa [h5,h6]⟩
  refine ⟨?_,hs.mono fun _ hz => hz.2.2⟩
  intro i
  cases i
  · exact dv.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1)
  · exact dw.congr_of_eventuallyEq (hs.mono fun _ hz => hz.2.1)

def gap (u : ℝ) := q*(1-u)-1
def base (u : ℝ) := Real.log u + Real.log (gap u)/m
def det (u : ℝ) := m*gap u-q*u

theorem det_pos (ht : Good l) : 8 ≤ det (a l) := by
  change 8 ≤ m*kappa l-q*a l
  have hz := mul_le_mul Chart.m_bounds.1.le ht.kleft.1.le (by norm_num) Chart.m_pos.le
  have hs := mul_le_mul Chart.q_bounds.2.le ht.low.2.le ht.turns.pos.le (by norm_num)
  change q*a l ≤ _ at hs
  linarith only [hz,hs]

theorem base_eq (ht : Good l) : base (a l) = F l := by
  have he : gap (a l) = Peak77.Nominal.kAt (F l) (a l) := ht.turns.lo
  rw [base,he,Peak77.Nominal.kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

theorem gap_der (u : ℝ) : HasDerivAt gap (-q) u := by
  apply ((((hasDerivAt_id' u).const_sub 1).const_mul q).sub_const 1).congr_deriv
  ring

theorem base_der (hu : 0 < u) (hv : 0 < gap u) :
    HasDerivAt base (det u/(m*gap u*u)) u := by
  apply (((hasDerivAt_id' u).log hu.ne').add (((gap_der u).log hv.ne').div_const m)).congr_deriv
  unfold det
  field_simp [Chart.m_pos.ne']
  ring

theorem gap_pos (ht : Good l) : 0 < gap (a l) := lt_trans (by norm_num) ht.kleft.1

theorem turn (ht : Good l) : DifferentiableAt ℝ a l ∧
    (∀ᶠ z in 𝓝 l, Peak77.Nominal.Turns (F z) (a z) (b z)) := by
  have hp := ht.turns.pos
  have hv := gap_pos ht
  have hf : ContDiffAt ℝ 1 base (a l) := by
    have he : ContDiffAt ℝ 1 gap (a l) := by unfold gap; fun_prop
    exact (contDiffAt_id.log hp.ne').add ((he.log hv.ne').div_const m)
  have hn : deriv base (a l) ≠ 0 := by
    rw [(base_der hp hv).deriv]
    exact (div_pos (lt_of_lt_of_le (by norm_num) (det_pos ht))
      (mul_pos (mul_pos Chart.m_pos hv) hp)).ne'
  obtain ⟨w,hw,dw,pw⟩ := inverse hf hn (F_der (b_pos_of_scale ht.scale)).differentiableAt (base_eq ht)
  have hc := dw.continuousAt
  have hd := (gap_der (w l)).continuousAt.comp hc
  have hu : w l < b l := hw ▸ ht.turns.order
  rw [← hw] at hp hv
  have hs : ∀ᶠ z in 𝓝 l, a z = w z ∧ Peak77.Nominal.Turns (F z) (a z) (b z) := by
    filter_upwards [pw,hc.eventually (lt_mem_nhds hp),hd.eventually (lt_mem_nhds hv),
      hc.eventually_lt (b_der l).continuousAt hu] with z hz h1 h2 h3
    have h4 : Peak77.Nominal.Turns (F z) (w z) (b z) := by
      refine ⟨h1,h3,?_,?_⟩
      · change gap (w z) = _
        rw [Peak77.Nominal.kAt,← hz,base,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',
          Real.exp_log (show 0 < gap (w z) from h2)]
      · change q*(1-b z)-1 = _
        rw [qb,Peak77.Nominal.kAt,F,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne']
    have h5 : a z = w z := congrArg Prod.fst h4.eq
    exact ⟨h5,by rwa [h5]⟩
  exact ⟨dw.congr_of_eventuallyEq (hs.mono fun _ hz => hz.1),hs.mono fun _ hz => hz.2⟩

end Move

theorem Good.x_der (ht : Good l) (i : Bool) : DifferentiableAt ℝ (x i) l := (Move.both ht).1 i
theorem Good.a_der (ht : Good l) : DifferentiableAt ℝ a l := (Move.turn ht).1

end
end PK77

/-! # Substitution along the two exterior arcs -/
namespace PK77
noncomputable section
open Quartic77.Fixed Set MeasureTheory
open Peak77.Nominal (uD wD uAbs wAbs uD_cont wD_cont prim_diff)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

theorem uTerm_eq (l s : ℝ) : uTerm l s =
    -tau l*(uD (F l) (z l s)*(-6*(b l-a l)*t s)) := by
  unfold uTerm weight uD uAbs U D
  rw [kAt_eq]
  unfold k
  rw [div_eq_mul_inv (Quartic77.Fixed.Dyadic.ChordForm.H₂ _ * _),mul_inv_rev,inv_div]
  field_simp [(tau_pos l).ne']

theorem wTerm_eq (l s : ℝ) : wTerm l s =
    -tau l*(wD (F l) (z l s)*(-6*(b l-a l)*t s)) := by
  unfold wTerm weight wD wAbs W
  rw [kAt_eq]
  unfold k
  rw [div_eq_mul_inv (Quartic77.Fixed.Dyadic.ChordForm.H₁ _ * _),mul_inv_rev,inv_div]
  field_simp [(tau_pos l).ne']

namespace Good
variable (ht : Good l)
include ht

theorem uTerm_cont (hs : s ∈ I) : ContinuousAt (uTerm l) s := by
  rw [show uTerm l = _ from funext (uTerm_eq l)]
  exact continuousAt_const.mul (((uD_cont _ (ht.z_pos hs)).comp (z_der l s).continuousAt).mul
    (by unfold t; fun_prop))

theorem wTerm_cont (hs : s ∈ I) : ContinuousAt (wTerm l) s := by
  rw [show wTerm l = _ from funext (wTerm_eq l)]
  exact continuousAt_const.mul (((wD_cont _ (ht.z_pos hs)).comp (z_der l s).continuousAt).mul
    (by unfold t; fun_prop))

theorem density_cont (sym : Bool) (hs : s ∈ I) : ContinuousAt (density sym l) s := by
  cases sym
  · exact (ht.uTerm_cont hs).add (ht.wTerm_cont hs)
  · exact continuousAt_const.mul (ht.uTerm_cont hs)

private theorem pull {v w : ℝ} (hv : v ∈ I) (hw : w ∈ I) (G g : ℝ → ℝ)
    (hc : ∀ {x}, 0 < x → ContinuousAt G x)
    (hg : ∀ s, g s = -tau l*(G (z l s)*(-6*(b l-a l)*t s))) :
    (∫ s in v..w, g s) = tau l*(∫ x in z l w..z l v, G x) := by
  have he : ContinuousOn G (z l '' uIcc v w) := by
    rintro _ ⟨s,hs,rfl⟩
    exact (hc (ht.z_pos (uIcc_subset_Icc hv hw hs))).continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv' (fun s _ => z_der l s)
    (show ContinuousOn (fun s => -6*(b l-a l)*t s) (uIcc v w) by unfold t; fun_prop) he
  simp only [Function.comp_apply] at h
  rw [funext hg,intervalIntegral.integral_const_mul,h,
    intervalIntegral.integral_symm (z l w) (z l v)]
  ring

theorem whole_eq : whole l = 2*tau l*(∫ z in a l..b l, uD (F l) z) := by
  unfold whole
  change (∫ s in (0:ℝ)..1, 2*uTerm l s) = _
  rw [intervalIntegral.integral_const_mul,
    ht.pull (by norm_num : (0:ℝ) ∈ I) (by norm_num : (1:ℝ) ∈ I) _ _
      (uD_cont (F l)) (uTerm_eq l),z_zero,z_one]
  ring

theorem patch_eq : patch l = tau l*((∫ z in Q (x false l)..Q (x true l), wD (F l) z) -
    (∫ z in Q (x false l)..Q (x true l), uD (F l) z)) := by
  have hm := uIcc_subset_Icc (ht.y_mem true) (ht.y_mem false)
  have hw : IntervalIntegrable (wTerm l) volume (y true l) (y false l) :=
    ContinuousOn.intervalIntegrable fun _ hs => (ht.wTerm_cont (hm hs)).continuousWithinAt
  have hu : IntervalIntegrable (uTerm l) volume (y true l) (y false l) :=
    ContinuousOn.intervalIntegrable fun _ hs => (ht.uTerm_cont (hm hs)).continuousWithinAt
  unfold patch
  rw [intervalIntegral.integral_sub hw hu,
    ht.pull (ht.y_mem true) (ht.y_mem false) _ _ (uD_cont (F l)) (uTerm_eq l),
    ht.pull (ht.y_mem true) (ht.y_mem false) _ _ (wD_cont (F l)) (wTerm_eq l),
    ht.marks,ht.marks,mul_sub]

end Good
end
end PK77

/-! # Numerical residuals defining a peak anchor -/
namespace PK77
set_option autoImplicit false

structure Anchor (l a0 l0 r0 sr sl tol : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_le : tol ≤ 1/10^80
  scale : 1/10^60 < tau l ∧ tau l < 66/100000
  turn : 90461/100000 < b l ∧ b l < 9047/10000
  low : 825/1000 < a0 ∧ a0 < 9038/10000
  kleft : 95/10000 < q*(1-a0)-1 ∧ q*(1-a0)-1 < 12/10
  left : -24/100 < l0 ∧ l0 < -12485/100000
  right : -12455/100000 < r0 ∧ r0 < -1231/10000
  dl : den l0 < -5/10
  dr : 5/10 < den r0
  lk : -34/100 < K l0 ∧ K l0 < -3/1000
  rk : -13/1000 < K r0 ∧ K r0 < -(1/10^60)
  lower : 41/1000 < sr ∧ sr < 49/100
  upper : 51/100 < sl ∧ sl < 969/1000
  lq : |Q l0-zz (b l) a0 sl| ≤ tol
  rq : |Q r0-zz (b l) a0 sr| ≤ tol
  lj : |K l0*JJ (b l) a0 sl+tau l| ≤ tau l*tol
  rj : |K r0*JJ (b l) a0 sr+tau l| ≤ tau l*tol
  aj : |(q*(1-a0)-1)*JJ (b l) a0 1-tau l| ≤ tau l*tol

end PK77

/-! # Initial inequalities for validating a peak anchor -/
namespace PK77.Cert
set_option autoImplicit false

structure Initial (l a0 sr sl tol : ℝ) : Prop where
  tol_pos : 0 < tol
  tol_le : tol ≤ 1/10^80
  scale : 1/10^60 < tau l ∧ tau l < 66/100000
  turn : 90461/100000 < b l ∧ b l < 9047/10000
  low : 825/1000 < a0 ∧ a0 < 9038/10000
  lower : 41/1000 < sr ∧ sr < 49/100
  upper : 51/100 < sl ∧ sl < 969/1000

end PK77.Cert
