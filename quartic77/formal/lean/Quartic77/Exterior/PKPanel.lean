import Quartic77.Exterior.PKCommon
import Quartic77.Exterior.PKAnchor
import Quartic77.Early.Arithmetic

/- Adapted from Quartic75.Exterior PKResidual, PKPointBase, PKPointRad, PKPoint, PKPanelBase, PKPanelJ, PKPanel. -/

/-! # Pointwise residuals on the cubic interpolation between turns -/
namespace PK77
noncomputable section
open Quartic77.Fixed
open Quartic77.Fixed.Dyadic.ChordForm (delta H₁ H₂)
set_option autoImplicit false

def M (sym : Bool) (z u w : ℝ) :=
  if sym then 2*(H₂ z*u) else H₂ z*u + H₁ z*w

structure Residual (l a₀ tol : ℝ) (sym : Bool) (s d j v w r : ℝ) : Prop where
  v_pos : 0 ≤ v
  w_pos : 0 ≤ w
  v_res : |j*(delta*(t s)^2*v^2 - q*(1-zz (b l) a₀ s)+1)+tau l| ≤ tol
  w_res : sym = false → |j*(delta*w^2-1+p-p*zz (b l) a₀ s)-tau l| ≤ tol
  r_res : |(zz (b l) a₀ s)^2*r -
    6*d*(b l-a₀)*t s*j*M sym (zz (b l) a₀ s) (t s*v) w| ≤ tol

end
end PK77

/-! # Stability of the model when the lower turning point moves -/
namespace PK77
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
open Quartic77.Fixed.Dyadic.ChordForm (H₁ H₂)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l s : ℝ}

def power (b x : ℝ) := Real.exp (Chart.m*(Real.log x-Real.log b))

theorem power_dist {b x y : ℝ} (hx : x ∈ Icc (8/10:ℝ) b) (hy : y ∈ Icc (8/10:ℝ) b) :
    |power b x-power b y| ≤ 4000*|x-y| := by
  have hD (z : ℝ) (h : z ∈ Icc (8/10:ℝ) b) :
      HasDerivWithinAt (power b) (power b z * (Chart.m / z)) (Icc (8/10:ℝ) b) z := by
    have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.1
    apply HasDerivAt.hasDerivWithinAt
    apply (((Real.hasDerivAt_log hz.ne').sub_const (Real.log b)).const_mul Chart.m).exp.congr_deriv
    rfl
  have hL (z : ℝ) (h : z ∈ Icc (8/10:ℝ) b) : ‖power b z * (Chart.m / z)‖ ≤ 4000 := by
    have hz : 0 < z := lt_of_lt_of_le (by norm_num) h.1
    have he : power b z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      Chart.m_pos.le (sub_nonpos.mpr (Real.log_le_log hz h.2)))
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (show 0 < power b z from Real.exp_pos _) (div_pos Chart.m_pos hz))]
    exact (mul_le_of_le_one_left (div_pos Chart.m_pos hz).le he).trans
      ((div_le_iff₀ hz).mpr (by linarith only [h.1,Chart.m_bounds.2]))
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hL (convex_Icc _ _) hy hx

theorem H_diff {a b c x y : ℝ} (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |Quartic77.Fixed.Dyadic.ChordForm.H a b c x-Quartic77.Fixed.Dyadic.ChordForm.H a b c y| ≤ 54000*|x-y| := by
  unfold Quartic77.Fixed.Dyadic.ChordForm.H
  have hm := plus (prod m_size hb) (prod (prod m2 hc) (plus hx hy))
  have hd := prod hm (show |x-y| ≤ |x-y| from le_rfl)
  convert hd using 1
  · congr 1
    ring
  · ring

theorem density_eq (sym : Bool) (l s : ℝ) :
    density sym l s = 6*(b l-a l)*(t s*J l s*M sym (z l s) (U l s) (W l s)) / (z l s)^2 := by
  cases sym <;> simp only [density,Bool.false_eq_true,if_false,if_true,uTerm,wTerm,weight,M] <;> ring

theorem square_half {x : ℝ} (h : 8/10 ≤ x) : 1/2 ≤ x^2 := by nlinarith only [h]

theorem Good.M_size (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |M sym (z l s) (U l s) (W l s)| ≤ 108000 := by
  have hz : |z l s| ≤ 1 := by rw [abs_of_pos (ht.z_pos hs)]; linarith only [(ht.z_bounds hs).2]
  have hu : |U l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ U l s from Real.sqrt_nonneg _)]; exact ht.U_upper hs
  have hw : |W l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ W l s from Real.sqrt_nonneg _)]; exact (ht.W_bounds hs).2
  have h1 := prod (H_size a3_size a4_size a5_size hz) hu
  have h2 := prod (H_size a0_size a1_size a2_size hz) hw
  cases sym
  · exact (plus h1 h2).trans (by norm_num)
  · exact (prod (by norm_num : |(2:ℝ)| ≤ 2) h1).trans (by norm_num)

theorem Good.M_weight (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |t s*J l s*M sym (z l s) (U l s) (W l s)| ≤ 108000 := by
  have hu : |t s| ≤ 1 := by rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]
  have hw : |J l s| ≤ 1 := by rw [abs_of_pos (J_pos l s)]; exact ht.J_le_one hs
  exact (prod (prod hu hw) (ht.M_size sym hs)).trans (by norm_num)

theorem Good.density_size (ht : Good l) (sym : Bool) (hs : s ∈ I) :
    |density sym l s| ≤ 10^6 := by
  have hq := square_half (show 8/10 ≤ z l s by linarith only [(ht.z_bounds hs).1])
  have hv : |6*(b l-a l)| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.turns.order],
    by linarith only [ht.turn.2,ht.low.1]⟩
  rw [density_eq,abs_div,abs_of_nonneg (sq_nonneg (z l s)),div_le_iff₀ (sq_pos_of_pos (ht.z_pos hs))]
  exact (prod hv (ht.M_weight sym hs)).trans (by linarith only [hq])

structure Near (l a₀ tol s j : ℝ) : Prop where
  nn : 0 ≤ tol
  zmem : zz (b l) a₀ s ∈ Icc (8/10:ℝ) (b l)
  zerr : |zz (b l) a₀ s-z l s| ≤ 10^4*tol
  jerr : |j-J l s| ≤ 10^8*tol
  jsize : |j| ≤ 2
  width : |6*(b l-a₀)| ≤ 1

theorem near {a₀ tol j : ℝ} (ht : Good l) (hs : s ∈ I)
    (htol : tol ≤ 1/10^80) (ha : |a₀-a l| ≤ 10^4*tol)
    (hj : |j-JJ (b l) a₀ s| ≤ tol) : Near l a₀ tol s j := by
  have hp := (abs_nonneg _).trans hj
  have hl : 8/10 ≤ a₀ := by linarith only [(abs_le.mp ha).1,htol,ht.low.1]
  have hu : a₀ ≤ b l := by linarith only [(abs_le.mp ha).2,htol,ht.turn.1,ht.low.2]
  have h0 := zz_mem hu hs
  have h1 : zz (b l) a₀ s ∈ Icc (8/10:ℝ) (b l) := ⟨hl.trans h0.1,h0.2⟩
  have h2 : z l s ∈ Icc (8/10:ℝ) (b l) := ⟨by linarith only [(ht.z_bounds hs).1],(ht.z_mem hs).2⟩
  have hd : |zz (b l) a₀ s-z l s| ≤ 10^4*tol := by
    rw [show zz (b l) a₀ s-z l s = (a₀-a l)*H s by unfold z zz; ring,
      abs_mul,abs_of_nonneg (H_mem hs).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (H_mem hs).2).trans ha
  have hf : |JJ (b l) a₀ s-J l s| ≤ 4000*|zz (b l) a₀ s-z l s| := power_dist h1 h2
  have hv : |j-J l s| ≤ 10^8*tol := by
    linarith only [abs_sub_le j (JJ (b l) a₀ s) (J l s),hj,hd,hf,hp]
  refine ⟨hp,h1,hd,hv,?_,?_⟩
  · rw [abs_le] at hv ⊢
    constructor <;> linarith only [hv.1,hv.2,htol,J_pos l s,ht.J_le_one hs]
  · exact abs_le.mpr ⟨by linarith only [hu],by linarith only [hl,ht.turn.2]⟩

end
end PK77

/-!
# Weighted error of a radical

The factor t = s(1-s) from the Jacobian absorbs the possible
loss in recovering a radical from its square at either turn.
-/
namespace PK77
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l a₀ tol s d j v w r : ℝ} {sym : Bool}

private theorem radical {X Y : ℝ} (hs : s ∈ I) (hn : 0 ≤ X) (hy : 1/100*t s ≤ Y)
    (hr : |j*delta*(X^2-Y^2)| ≤ 3*10^8*tol) :
    |t s*j*(X-Y)| ≤ 4*10^9*tol := by
  have htol : 0 ≤ tol := by linarith only [hr,abs_nonneg (j*delta*(X^2-Y^2))]
  have he : 0 ≤ X+Y := by linarith only [hn,hy,t_nn hs]
  have ht : t s ≤ 12*delta*(X+Y) := by
    linarith only [hy,hn,he,mul_le_mul_of_nonneg_right delta_range.1.le he]
  have ha := mul_le_mul_of_nonneg_right ht (abs_nonneg (j*(X-Y)))
  rw [show j*delta*(X^2-Y^2) = (delta*(X+Y))*(j*(X-Y)) by ring,abs_mul,
    abs_of_nonneg (mul_nonneg delta_pos.le he)] at hr
  rw [mul_assoc,abs_mul,abs_of_nonneg (t_nn hs)]
  linarith only [ha,hr,htol]

theorem Residual.rad (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j) :
    |t s*j*(t s*v-U l s)| ≤ 4*10^9*tol ∧ (sym = false → |t s*j*(w-W l s)| ≤ 4*10^9*tol) := by
  let z0 := zz (b l) a₀ s
  have hk : |k l s| ≤ 2 := by rw [abs_of_pos (k_pos l s)]; linarith only [ht.k_bound hs]
  have hg : J l s*k l s = tau l := mul_div_cancel₀ _ (J_pos l s).ne'
  have hu := (eq_div_iff delta_pos.ne').mp (ht.U_sq hs)
  have hw := (eq_div_iff delta_pos.ne').mp (ht.W_sq hs)
  unfold D at hu
  have ha : |q| ≤ 13 := by
    change |(Data.q:ℝ)| ≤ 13
    exact abs_le.mpr ⟨by linarith only [Chart.q_bounds.1],by linarith only [Chart.q_bounds.2]⟩
  have hb : |p| ≤ 13 := by
    change |(Data.p:ℝ)| ≤ 13
    exact abs_le.mpr ⟨by linarith only [Chart.p_bounds.1],by linarith only [Chart.p_bounds.2]⟩
  have hq := prod (prod hn.jsize ha) hn.zerr
  have hv := prod (prod hn.jsize hb) hn.zerr
  have hh := prod hn.jerr hk
  constructor
  · apply radical hs (mul_nonneg (t_nn hs) hp.v_pos) (ht.U_lower hs)
    have he : j*delta*((t s*v)^2-(U l s)^2) =
        (j*(delta*(t s)^2*v^2-q*(1-z0)+1)+tau l)-j*q*(z0-z l s)+(j-J l s)*k l s := by
      linear_combination -j*hu+hg
    rw [he]
    exact (plus (minus hp.v_res hq) hh).trans (by linarith only [hn.nn])
  · intro hc
    apply radical hs hp.w_pos (by linarith only [t_bound s,(ht.W_bounds hs).1])
    have he : j*delta*(w^2-(W l s)^2) =
        (j*(delta*w^2-1+p-p*z0)-tau l)+j*p*(z0-z l s)-(j-J l s)*k l s := by
      linear_combination -j*hw-hg
    rw [he]
    exact (minus (plus (hp.w_res hc) hv) hh).trans (by linarith only [hn.nn])

end
end PK77

/-! # From the cleared polynomial residuals to the peak density -/
namespace PK77
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l a₀ tol s d j v w r : ℝ} {sym : Bool}

private theorem weighted {a b c X Y : ℝ}
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6)
    (hY : |Y| ≤ 1) (hd : |t s*j*(X-Y)| ≤ 4*10^9*tol) :
    |t s*j*(Quartic77.Fixed.Dyadic.ChordForm.H a b c (zz (PK77.b l) a₀ s)*X) -
      t s*J l s*(Quartic77.Fixed.Dyadic.ChordForm.H a b c (z l s)*Y)| ≤ (3*10^14)*tol := by
  let F := Quartic77.Fixed.Dyadic.ChordForm.H a b c
  let z0 := zz (PK77.b l) a₀ s
  have hz0 : |z0| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hn.zmem.1],by linarith only [hn.zmem.2,ht.turn.2]⟩
  have hz : |z l s| ≤ 1 := by rw [abs_of_pos (ht.z_pos hs)]; linarith only [(ht.z_bounds hs).2]
  have h1 := H_size ha hb hc hz0
  have h2 := H_size ha hb hc hz
  have hD : |F z0-F (z l s)| ≤ 54000*10^4*tol :=
    (H_diff hb hc hz0 hz).trans (by linarith only [hn.zerr])
  have hw : |t s| ≤ 1 := by rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]
  have hX := prod h1 hd
  have hZ := prod (prod hw hY) (plus (prod hn.jsize hD) (prod hn.jerr h2))
  change |t s*j*(F z0*X)-t s*J l s*(F (z l s)*Y)| ≤ _
  rw [show t s*j*(F z0*X)-t s*J l s*(F (z l s)*Y) =
      F z0*(t s*j*(X-Y))+(t s*Y)*(j*(F z0-F (z l s))+(j-J l s)*F (z l s)) by ring]
  exact (plus hX hZ).trans (by linarith only [hn.nn])

theorem Residual.mass (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j) :
    |t s*j*M sym (zz (b l) a₀ s) (t s*v) w -
      t s*J l s*M sym (z l s) (U l s) (W l s)| ≤ 2*(3*10^14)*tol := by
  obtain ⟨hu,hw⟩ := hp.rad ht hs hn
  have vu : |U l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ U l s from Real.sqrt_nonneg _)]; exact ht.U_upper hs
  have vw : |W l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ W l s from Real.sqrt_nonneg _)]; exact (ht.W_bounds hs).2
  have hU := weighted ht hs hn a3_size a4_size a5_size vu hu
  cases sym <;> simp only [M,Bool.false_eq_true,if_false,if_true,Quartic77.Fixed.Dyadic.ChordForm.H₁,Quartic77.Fixed.Dyadic.ChordForm.H₂]
  · have hW := weighted ht hs hn a0_size a1_size a2_size vw (hw rfl)
    convert plus hU hW using 1
    · congr 1
      ring
    · ring
  · convert prod (by norm_num : |(2:ℝ)| ≤ 2) hU using 1
    · congr 1
      ring
    · ring

theorem Residual.point (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hd : |d| ≤ 1) (htol : tol ≤ 1/10^80)
    (ha : |a₀-a l| ≤ 10^4*tol) (hj : |j-JJ (b l) a₀ s| ≤ tol) :
    |r-d*density sym l s| ≤ 10^16*tol := by
  let z0 := zz (b l) a₀ s
  let z1 := z l s
  let m0 := t s*j*M sym z0 (t s*v) w
  let m1 := t s*J l s*M sym z1 (U l s) (W l s)
  let y := density sym l s
  have hn := near ht hs htol ha hj
  have hr : |z0^2*r-d*(6*(b l-a₀))*m0| ≤ tol := by
    convert hp.r_res using 1
    congr 1
    unfold z0 m0
    ring
  have hy : y*z1^2 = 6*(b l-a l)*m1 :=
    (eq_div_iff (pow_ne_zero 2 (ht.z_pos hs).ne')).mp (density_eq sym l s)
  have hsum : |z0+z1| ≤ 2 := abs_le.mpr ⟨by linarith only [hn.zmem.1,ht.z_pos hs],
    by linarith only [hn.zmem.2,ht.turn.2,(ht.z_bounds hs).2]⟩
  have h2 := prod (prod hd hn.width) (hp.mass ht hs hn)
  have h3 := prod (prod (prod hd (by norm_num : |(6:ℝ)| ≤ 6)) ha) (ht.M_weight sym hs)
  have h4 := prod (prod hd (ht.density_size sym hs)) (prod hn.zerr hsum)
  have hi : |z0^2*(r-d*y)| ≤ 10^15*tol := by
    rw [show z0^2*(r-d*y) = (z0^2*r-d*(6*(b l-a₀))*m0) + d*(6*(b l-a₀))*(m0-m1)
      - (d*6*(a₀-a l))*m1 - (d*y)*((z0-z1)*(z0+z1)) by linear_combination -d*hy]
    exact (minus (minus (plus hr h2) h3) h4).trans (by linarith only [hn.nn])
  rw [abs_mul,abs_of_nonneg (sq_nonneg z0)] at hi
  have hsq : 1/2 ≤ z0^2 := square_half hn.zmem.1
  linarith only [hi,mul_le_mul_of_nonneg_right hsq (abs_nonneg (r-d*y)),hn.nn]


end
end PK77

/-! # Polynomial panels on the exterior peaks -/
namespace PK77.Panel
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (delta H₁ H₂)
noncomputable section
set_option autoImplicit false
export Mid77 (X X_left X_right X_der)
export Wide77 (d X_mem)

def jtol (l tol : ℝ) := tau l * tol / 100000

local notation "I" => Icc (-1:ℝ) 1

structure ArcPanel (l A tol : ℝ) (sym : Bool) (a b ji jf : ℝ) (pj pv pw pr : ℝ → ℝ) : Prop where
  le : a ≤ b
  dj : Differentiable ℝ pj
  cr : Continuous pr
  ini : |pj (-1) - ji| ≤ 2*jtol l tol
  term : |pj 1 - jf| ≤ 2*jtol l tol
  ode : ∀ u ∈ I, |zz (PK77.b l) A (X a b u)*deriv pj u +
      6*Chart.m*d a b*(PK77.b l-A)*t (X a b u)*pj u| ≤ jtol l tol
  res : ∀ u ∈ I, Residual l A tol sym (X a b u) (d a b) (pj u) (pv u) (pw u) (pr u)

/-- Ordered panels. Neighbors use a common marker for J at their meeting point. -/
inductive ASum (l A tol : ℝ) (sym : Bool) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | one {a b ji jf : ℝ} {pj pv pw pr : ℝ → ℝ} (p : ArcPanel l A tol sym a b ji jf pj pv pw pr) :
      ASum l A tol sym 1 a b ji jf (∫ t in (-1:ℝ)..1, pr t)
  | add {n m : ℕ} {a b c ji jc jf v w : ℝ}
      (p : ASum l A tol sym n a c ji jc v) (q : ASum l A tol sym m c b jc jf w) :
      ASum l A tol sym (n+m) a b ji jf (v+w)

theorem ASum.le {l A tol : ℝ} {sym : Bool} {n : ℕ} {a b ji jf v : ℝ}
    (p : ASum l A tol sym n a b ji jf v) : a ≤ b := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

end
end PK77.Panel

/-! # Contractive error estimate for the auxiliary exponential -/
namespace PK77.Panel

open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false

local notation "I" => Icc (-1:ℝ) 1
variable {l A tol a b ji jf t : ℝ} {sym : Bool} {pj pv pw pr : ℝ → ℝ}

theorem jtol_nn (hl : 0 ≤ tol) : 0 ≤ jtol l tol :=
  div_nonneg (mul_nonneg (tau_pos _).le hl) (by norm_num)

/-- The integrating factor is normalized at the evaluation point.
    Its magnitude never exceeds one on the preceding interval. -/
theorem ArcPanel.j_error (p : ArcPanel l A tol sym a b ji jf pj pv pw pr)
    (hA : 1/2 ≤ A) (hab : A < PK77.b l)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hl : 0 ≤ tol) (ht : t ∈ I) :
    |pj t-JJ (PK77.b l) A (X a b t)| ≤ |ji-JJ (PK77.b l) A a| + 6*jtol l tol := by
  let Z := X a b
  let M := fun s => JJ (PK77.b l) A (Z t) / JJ (PK77.b l) A (Z s)
  let E := fun s => (pj s-JJ (PK77.b l) A (Z s))*M s
  let R := fun s => ((zz (PK77.b l) A (Z s))*deriv pj s + 6*Chart.m*d a b*(PK77.b l-A)*PK77.t (Z s)*pj s) / (zz (PK77.b l) A (Z s)) * M s
  have hw := jtol_nn (l:=l) hl
  have hx (s : ℝ) (hs : s ∈ I) : Z s ∈ Icc 0 1 :=
    ⟨ha.trans (X_mem p.le hs).1,(X_mem p.le hs).2.trans hb⟩
  have hz (s : ℝ) (hs : s ∈ I) : 1/2 ≤ zz (PK77.b l) A (Z s) :=
    hA.trans (zz_mem hab.le (hx s hs)).1
  have hm (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : |M s| ≤ 1 := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hu : Z s ≤ Z t := by
      unfold Z X
      linarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr p.le)]
    unfold M
    rw [abs_of_pos (div_pos (JJ_pos _ _ _) (JJ_pos _ _ _))]
    exact (div_le_one (JJ_pos _ _ _)).mpr (JJ_anti (by linarith only [hA]) hab (hx s hs') (hx t ht) hu)
  have hd (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) :
      HasDerivWithinAt E (R s) (Icc (-1:ℝ) t) s := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    have hz' : 0 < zz (PK77.b l) A (Z s) := (by norm_num : (0:ℝ)<1/2).trans_le (hz s hs')
    have hJ : HasDerivAt (fun u => JJ (PK77.b l) A (Z u))
        (-6*Chart.m*(PK77.b l-A)*PK77.t (Z s)*JJ (PK77.b l) A (Z s)/zz (PK77.b l) A (Z s)*d a b) s :=
      (JJ_der hz').comp s (X_der a b s)
    have hM := (hasDerivAt_const s (JJ (PK77.b l) A (Z t))).div hJ (JJ_pos _ _ _).ne'
    apply HasDerivAt.hasDerivWithinAt
    apply (((p.dj s).hasDerivAt.sub hJ).mul hM).congr_deriv
    have h₁ := (JJ_pos (PK77.b l) A (Z s)).ne'
    have h₂ : zz (PK77.b l) A (Z s) ≠ 0 := by linarith only [hz s hs']
    dsimp only [R,M,Pi.sub_apply,Pi.div_apply]
    field_simp
    ring
  have he (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : ‖R s‖ ≤ 2*jtol l tol := by
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans ht.2⟩
    change |R s| ≤ _
    exact (Cap77.Geom.prod (Cap77.Geom.divide (p.ode s hs') (hz s hs') (by norm_num))
      (hm s hs)).trans_eq (by ring)
  have h0 : (-1:ℝ) ∈ Icc (-1:ℝ) t := ⟨le_rfl,ht.1⟩
  have h1 : t ∈ Icc (-1:ℝ) t := ⟨ht.1,le_rfl⟩
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he (convex_Icc _ _) h0 h1
  simp only [Real.norm_eq_abs] at hv
  have hu : |t-(-1)| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hF := hv.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hw))
  have hl' : |E (-1)| ≤ |pj (-1) - JJ (PK77.b l) A a| := by
    unfold E
    rw [show Z (-1) = a from X_left _ _,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm (-1) h0)
  have hr' : E t = pj t-JJ (PK77.b l) A (X a b t) := by
    unfold E M Z
    rw [div_self (JJ_pos _ _ _).ne',mul_one]
  rw [← hr']
  linarith only [abs_sub_abs_le_abs_sub (E t) (E (-1)),hF,hl',p.ini,
    abs_sub_le (pj (-1)) ji (JJ (PK77.b l) A a)]

theorem ASum.j_error {n : ℕ} {v : ℝ} (p : ASum l A tol sym n a b ji jf v)
    (hA : 1/2 ≤ A) (hab : A < PK77.b l)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hl : 0 ≤ tol) :
    |jf-JJ (PK77.b l) A b| ≤ |ji-JJ (PK77.b l) A a| + (n:ℝ)*8*jtol l tol := by
  induction p with
  | @one a b ji jf pj pv pw pr p =>
    have h := p.j_error hA hab ha hb hl (show (1:ℝ) ∈ I by norm_num)
    rw [X_right] at h
    have ht := p.term
    rw [abs_sub_comm] at ht
    simp only [Nat.cast_one]
    linarith only [h,ht,abs_sub_le jf (pj 1) (JJ (PK77.b l) A b)]
  | add p q ih ih' =>
    rw [Nat.cast_add]
    linarith only [ih ha (q.le.trans hb),ih' (ha.trans p.le) hb]

theorem markers {n m k : ℕ} {u v ju jv jw x y z : ℝ}
    (h : Cert.Initial l A u v tol)
    (p : ASum l A tol true n 0 u 1 ju x)
    (q : ASum l A tol sym m u v ju jv y)
    (r : ASum l A tol true k v 1 jv jw z)
    (hc : n+m+k ≤ 1000) :
    |ju-JJ (PK77.b l) A u| ≤ tau l*tol/2 ∧
    |jv-JJ (PK77.b l) A v| ≤ tau l*tol/2 ∧
    |jw-JJ (PK77.b l) A 1| ≤ tau l*tol/2 := by
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < PK77.b l := by linarith only [h.low.2,h.turn.1]
  have hp := p.j_error hA hab le_rfl (q.le.trans r.le) h.tol_pos.le
  have hq := q.j_error hA hab p.le r.le h.tol_pos.le
  have hr := r.j_error hA hab (p.le.trans q.le) le_rfl h.tol_pos.le
  rw [JJ_zero,sub_self,abs_zero] at hp
  have h₁ : (n:ℝ)+(m:ℝ)+(k:ℝ) ≤ 1000 := by exact_mod_cast hc
  have hj := jtol_nn (l:=l) h.tol_pos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ hj
  have h₃ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj
  have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hj
  unfold jtol at hp hq hr h₂ h₃ h₄ hj
  refine ⟨?_,?_,?_⟩ <;> linarith only [hp,hq,hr,hj,h₂,h₃,h₄]


end
end PK77.Panel

/-! # Accumulated integral error on the three exterior arcs -/
namespace PK77.Panel
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {l A left right sr sl tol i j ji jf v : ℝ} {n : ℕ} {sym : Bool}
local notation "I" => Icc (0:ℝ) 1

private theorem integrable (ht : Good l) (sym : Bool) (hi : i ∈ I) (hj : j ∈ I) :
    IntervalIntegrable (density sym l) volume i j :=
  ContinuousOn.intervalIntegrable fun _ hs =>
    (ht.density_cont sym (uIcc_subset_Icc hi hj hs)).continuousWithinAt

/-- The error of the incoming marker and all increments up to the
last panel must fit within the tolerance of the pointwise estimate. -/
theorem ASum.error (p : ASum l A tol sym n i j ji jf v)
    (h : Anchor l A left right sr sl tol) (hi : 0 ≤ i) (hj : j ≤ 1)
    (hb : |ji-JJ (b l) A i|+(n:ℝ)*8*jtol l tol ≤ tol) :
    |(∫ s in i..j, density sym l s)-v| ≤ (n:ℝ)*(2*10^16*tol) := by
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < b l := by linarith only [h.low.2,h.turn.1]
  have he : |A-a l| ≤ 10^4*tol := by linarith only [h.a_close,h.tol_pos]
  have ht := jtol_nn (l:=l) h.tol_pos.le
  induction p with
  | @one i j ji jf pj pv pw pr p =>
    have hc : ContinuousOn (density sym l) (Icc i j) := fun _ hs =>
      (h.good.density_cont sym ⟨hi.trans hs.1,hs.2.trans hj⟩).continuousWithinAt
    have hd : |d i j| ≤ 1 := by
      unfold d
      rw [abs_le]
      constructor <;> linarith only [hi,hj,p.le]
    have point (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :
        |pr s - d i j*density sym l (X i j s)| ≤ 10^16*tol := by
      have hx := X_mem p.le hs
      have hJ := p.j_error hA hab hi hj h.tol_pos.le hs
      simp only [Nat.cast_one] at hb
      exact (p.res s hs).point h.good ⟨hi.trans hx.1,hx.2.trans hj⟩ hd h.tol_le he
        (by linarith only [hJ,hb,ht])
    exact (Wide77.panel_error p.le p.cr hc point).trans_eq (by push_cast; ring)
  | @add n m i j c ji jc jf w z p q ih ih' =>
    have hm : c ∈ I := ⟨hi.trans p.le,q.le.trans hj⟩
    rw [Nat.cast_add] at hb
    have hp := ih hi hm.2 (by linarith only [hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht])
    have hq := ih' hm.1 hj (by linarith only [hb,p.j_error hA hab hi hm.2 h.tol_pos.le])
    exact Wide77.panels_add (integrable h.good sym ⟨hi,p.le.trans hm.2⟩ hm)
      (integrable h.good sym hm ⟨hm.1.trans q.le,hj⟩) hp hq

/-- Moving the two contacts affects only the middle correction. -/
private theorem shift (h : Anchor l A left right sr sl tol) :
    |(∫ s in sr..sl, wTerm l s-uTerm l s) - patch l| ≤ 4*10^16*tol := by
  let g := fun s => wTerm l s-uTerm l s
  have hu : sr ∈ I := ⟨by linarith only [h.lower.1],by linarith only [h.lower.2]⟩
  have hv : sl ∈ I := ⟨by linarith only [h.upper.1],by linarith only [h.upper.2]⟩
  have hx := h.good.y_mem true
  have hy := h.good.y_mem false
  have hi {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) : IntervalIntegrable g volume x z := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hs := uIcc_subset_Icc hx hz ht
    exact ((h.good.wTerm_cont hs).sub (h.good.uTerm_cont hs)).continuousWithinAt
  have size {x z : ℝ} (hx : x ∈ I) (hz : z ∈ I) : |∫ s in x..z, g s| ≤ 2*10^6*|z-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=g)
    intro s hs
    have hs' := uIcc_subset_Icc hx hz (uIoc_subset_uIcc hs)
    rw [Real.norm_eq_abs,show g s = density false l s-density true l s by
      simp only [g,density,Bool.false_eq_true,if_false,if_true]; ring]
    exact (Cap77.Geom.minus (h.good.density_size false hs') (h.good.density_size true hs')).trans_eq
      (by ring)
  have h₁ := size hu hx
  rw [abs_sub_comm (y true l)] at h₁
  change |(∫ s in sr..sl, g s)-(∫ s in y true l..y false l, g s)| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi hu hx) (hi hx hv),
    ← intervalIntegral.integral_add_adjacent_intervals (hi hx hy) (hi hy hv),
    show ∀ a b c : ℝ, a+(b+c)-b = a+c by intros; ring]
  exact (abs_add_le _ _).trans (by linarith only [h₁,size hy hv,h.sr_close,h.sl_close])

private theorem split (h : Good l) (hu : sr ∈ I) (hv : sl ∈ I) (full : Bool) :
    (∫ s in (0:ℝ)..sr, density true l s) + (∫ s in sr..sl, density full l s) +
      (∫ s in sl..(1:ℝ), density true l s) =
      whole l + (if full then 0 else ∫ s in sr..sl, wTerm l s-uTerm l s) := by
  have h0 : (0:ℝ) ∈ I := by norm_num
  have h1 : (1:ℝ) ∈ I := by norm_num
  unfold whole
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable h true h0 hv)
    (integrable h true hv h1),
    ← intervalIntegral.integral_add_adjacent_intervals (integrable h true h0 hu)
    (integrable h true hu hv)]
  cases full
  · simp only [Bool.false_eq_true,if_false]
    have he : (fun s => wTerm l s-uTerm l s) = (fun s => density false l s-density true l s) := by
      funext s
      simp only [density,Bool.false_eq_true,if_false,if_true]
      ring
    rw [he, intervalIntegral.integral_sub (integrable h false hu hv) (integrable h true hu hv)]
    ring
  · simp only [if_true,add_zero]

theorem error {m k : ℕ} {jr jl jw x y z : ℝ} {full : Bool}
    (h : Anchor l A left right sr sl tol)
    (p : ASum l A tol true n 0 sr 1 jr x)
    (q : ASum l A tol full m sr sl jr jl y)
    (r : ASum l A tol true k sl 1 jl jw z)
    (hc : n+m+k ≤ 1000) :
    |(if full then -(x+y+z) else x+y+z) - arc full l| ≤ 3*10^19*tol := by
  have ht := h.tol_pos.le
  have hj := jtol_nn (l:=l) ht
  have hu : sr ∈ I := ⟨p.le,q.le.trans r.le⟩
  have hv : sl ∈ I := ⟨p.le.trans q.le,r.le⟩
  have hA : 1/2 ≤ A := by linarith only [h.low.1]
  have hab : A < b l := by linarith only [h.low.2,h.turn.1]
  have hw : jtol l tol ≤ tol/100000 := by
    unfold jtol
    linarith only [mul_le_mul_of_nonneg_right h.scale.2.le ht,ht]
  have hc' : (n:ℝ)+(m:ℝ)+(k:ℝ) ≤ 1000 := by exact_mod_cast hc
  have hb : |1-JJ (b l) A 0|+((n:ℝ)+(m:ℝ)+(k:ℝ))*8*jtol l tol ≤ tol := by
    rw [JJ_zero,sub_self,abs_zero]
    linarith only [mul_le_mul_of_nonneg_right hc' hj,hw,ht]
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj
  have hk := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hj
  have h₁ := p.j_error hA hab le_rfl hu.2 ht
  have h₂ := q.j_error hA hab hu.1 hv.2 ht
  have hp := p.error h le_rfl hu.2 (by linarith only [hb,hm,hk])
  have hq := q.error h hu.1 hv.2 (by linarith only [hb,h₁,hk])
  have hr := r.error h hv.1 le_rfl (by linarith only [hb,h₁,h₂])
  have e := Cap77.Geom.plus (Cap77.Geom.plus hp hq) hr
  rw [← add_sub_add_comm, ← add_sub_add_comm, split h.good hu hv] at e
  have hs := mul_le_mul_of_nonneg_right hc' ht
  cases full
  · simp only [arc,Bool.false_eq_true,if_false,abs_le] at e ⊢
    have hsh := abs_le.mp (shift h)
    constructor <;> linarith only [e.1,e.2,hsh.1,hsh.2,hs,ht]
  · simp only [arc,if_true,abs_le] at e ⊢
    constructor <;> linarith only [e.1,e.2,hs,ht]


end
end PK77.Panel
