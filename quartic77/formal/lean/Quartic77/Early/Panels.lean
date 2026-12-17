import Quartic77.Early.Models
import Quartic77.Early.Axis
import Quartic75.Flow.LMPair

/- Adapted from Quartic75.Exterior PEPanel, PELowPhase, PELowRule, PELow. -/


/-! # Error propagation along the ordered early-peak panels -/
namespace Early77.Verify
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Icc (-1:ℝ) 1

variable {g : Curve} {s t a b ji jf v : ℝ} {n : ℕ} {pj pr : ℝ → ℝ}

namespace Curve

def validRange (g : Curve) : Prop :=
  match g.kind with
  | .low | .patch => 1/40 ≤ g.lo ∧ g.lo ≤ g.hi
  | .top | .wall => True
  | _ => 1/40 ≤ g.hi ∧ g.hi ≤ g.lo

theorem z_der (g : Curve) (s : ℝ) : HasDerivAt g.z (g.dz s) s := by
  have hh := ((hasDerivAt_id' s).const_mul g.gap).const_add g.lo
  have hl : HasDerivAt (fun z => g.lo+g.gap*z^2) (2*g.gap*s) s := by
    apply ((((hasDerivAt_id' s).pow 2).const_mul g.gap).const_add g.lo).congr_deriv
    ring
  have hu : HasDerivAt g.line g.gap s := hh.congr_deriv (mul_one _)
  rcases g with ⟨k,l,r,u⟩
  cases k <;> first | exact hl | exact hu | exact hasDerivAt_const s 1

private theorem ordered_z (ho : g.validRange) (hs : s ∈ I) (ht : t ∈ I) (hle : s ≤ t) :
    1/40 ≤ g.z s ∧ (if g.rise then g.z s ≤ g.z t else g.z t ≤ g.z s) := by
  have up {l r u v : ℝ} (h : 1/40 ≤ l ∧ l ≤ r) (hu : 0 ≤ u) (hv : u ≤ v) :
      1/40 ≤ l+(r-l)*u ∧ l+(r-l)*u ≤ l+(r-l)*v := by
    exact ⟨h.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.2) hu)),
      add_le_add_right (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h.2)) l⟩
  have dn {l r : ℝ} (h : 1/40 ≤ r ∧ r ≤ l) :
      1/40 ≤ l+(r-l)*s ∧ l+(r-l)*t ≤ l+(r-l)*s := by
    have hn := sub_nonpos.mpr h.2
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left hs.2 hn,h.1],
      add_le_add_right (mul_le_mul_of_nonpos_left hle hn) l⟩
  rcases g with ⟨k,l,r,u⟩
  cases k
  · exact up ho (sq_nonneg s) (by nlinarith only [hs.1,ht.1,hle])
  · exact up ho hs.1 hle
  · exact dn ho
  · exact dn ho
  · exact dn ho
  · exact ⟨by norm_num [z],le_rfl⟩
  · exact ⟨by norm_num [z],le_rfl⟩

theorem z_lower (ho : g.validRange) (hs : s ∈ I) : 1/40 ≤ g.z s :=
  (ordered_z ho hs hs le_rfl).1

theorem z_pos (ho : g.validRange) (hs : s ∈ I) : 0 < g.z s :=
  (by norm_num : (0:ℝ) < 1/40).trans_le (z_lower ho hs)

/-- This factor transports the phase without dividing by its initial value. -/
def factor (g : Curve) (s t : ℝ) := Real.exp (g.m*(Real.log (g.z s)-Real.log (g.z t)))

theorem factor_size (ho : g.validRange) (hs : s ∈ I) (ht : t ∈ I) (hle : s ≤ t) :
    |g.factor s t| ≤ 1 := by
  unfold factor
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  have he := (ordered_z ho hs ht hle).2
  by_cases h : g.rise = true
  · rw [if_pos h] at he
    rw [m,if_pos h]
    exact mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le (sub_nonpos.mpr (Real.log_le_log (z_pos ho hs) he))
  · rw [if_neg h] at he
    rw [m,if_neg h]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Chart.m_pos.le)
      (sub_nonneg.mpr (Real.log_le_log (z_pos ho ht) he))

theorem phase_eq (ho : g.validRange) (hs : s ∈ I) : g.phase s = g.start*g.factor 0 s := by
  have hu := z_pos ho (show (0:ℝ) ∈ I by norm_num)
  have hv := z_pos ho hs
  rw [phase,factor,Real.rpow_def_of_pos (div_pos hu hv),Real.log_div hu.ne' hv.ne',mul_comm _ g.m]

theorem phase_zero (ho : g.validRange) : g.phase 0 = g.start := by
  rw [phase_eq ho (by norm_num),factor,sub_self,mul_zero,Real.exp_zero,mul_one]

theorem transport (ho : g.validRange) (hs : s ∈ I) (ht : t ∈ I) :
    g.phase s*g.factor s t = g.phase t := by
  rw [phase_eq ho hs,phase_eq ho ht,mul_assoc,factor,factor,factor,←Real.exp_add]
  congr 2
  ring
end Curve

/-- Integrate the ODE residual against a positive factor of norm at most one. -/
theorem Panel.phase_error (p : Panel g a b ji jf pj pr) (ho : g.validRange)
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ J) :
    |pj t-g.phase (X a b t)| ≤ |ji-g.phase a|+81*jtol := by
  let Z := X a b
  let M := fun s => g.factor (Z s) (Z t)
  let R := fun s => (g.z (Z s)*deriv pj s+g.m*g.dz (Z s)*Wide77.d a b*pj s)/g.z (Z s)*M s
  have hx (s : ℝ) (hs : s ∈ J) : Z s ∈ I :=
    ⟨ha.trans (X_mem p.le hs).1,(X_mem p.le hs).2.trans hb⟩
  have sub : Icc (-1:ℝ) t ⊆ J := Icc_subset_Icc le_rfl ht.2
  have hm (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : |M s| ≤ 1 := by
    apply Curve.factor_size ho (hx s (sub hs)) (hx t ht)
    unfold Z X
    linarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr p.le)]
  have hd (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) :
      HasDerivWithinAt (fun u => pj u*M u) (R s) (Icc (-1:ℝ) t) s := by
    have hz := (Curve.z_pos ho (hx s (sub hs))).ne'
    have hZ : HasDerivAt (fun u => g.z (Z u)) (g.dz (Z s)*Wide77.d a b) s :=
      (g.z_der (Z s)).comp s (X_der a b s)
    have hM := (((hZ.log hz).sub_const (Real.log (g.z (Z t)))).const_mul g.m).exp
    apply HasDerivAt.hasDerivWithinAt
    apply ((p.dj s).hasDerivAt.mul hM).congr_deriv
    unfold R M Curve.factor
    field_simp
  have he (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : ‖R s‖ ≤ 40*jtol := by
    change |R s| ≤ _
    exact (Cap77.Geom.prod (Cap77.Geom.divide (p.ode s (sub hs))
      (Curve.z_lower ho (hx s (sub hs))) (by norm_num)) (hm s hs)).trans_eq (by ring)
  have h0 : (-1:ℝ) ∈ Icc (-1:ℝ) t := ⟨le_rfl,ht.1⟩
  have h1 : t ∈ Icc (-1:ℝ) t := ⟨ht.1,le_rfl⟩
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd he (convex_Icc _ _) h0 h1
  have hh : |t-(-1)| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hM : M t = 1 := by simp [M,Curve.factor]
  simp only [Real.norm_eq_abs,hM,mul_one] at hv
  have hF := hv.trans (mul_le_mul_of_nonneg_left hh (by unfold jtol; positivity))
  have hu := Curve.transport ho (hx (-1) (sub h0)) (hx t ht)
  change g.phase (Z (-1))*M (-1) = g.phase (Z t) at hu
  rw [show Z (-1) = a from X_left _ _] at hu
  have hL : |pj (-1)*M (-1)-g.phase (Z t)| ≤ |pj (-1)-g.phase a| := by
    rw [←hu,←sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hm _ h0)
  change |pj t-g.phase (Z t)| ≤ _
  linarith only [p.ini,hF,hL,abs_sub_le (pj t) (pj (-1)*M (-1)) (g.phase (Z t)),
    abs_sub_le (pj (-1)) ji (g.phase a)]

theorem Panels.le (p : Panels g n a b ji jf v) : a ≤ b := by
  induction p with
  | one p => exact p.le
  | add _ _ ih ih' => exact ih.trans ih'

theorem Panels.phase_error (p : Panels g n a b ji jf v) (ho : g.validRange)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    |jf-g.phase b| ≤ |ji-g.phase a|+(n:ℝ)*82*jtol := by
  induction p with
  | @one a b ji jf pj pr p =>
    have h := p.phase_error ho ha hb (show (1:ℝ) ∈ J by norm_num)
    rw [X_right] at h
    have ht := p.term
    rw [abs_sub_comm] at ht
    simp only [Nat.cast_one]
    linarith only [h,ht,abs_sub_le jf (pj 1) (g.phase b)]
  | add p q ih ih' =>
    rw [Nat.cast_add]
    linarith only [ih ha (q.le.trans hb),ih' (ha.trans p.le) hb]

private theorem budget (ho : g.validRange) (hn : n ≤ 500) (hi : |ji-g.start| ≤ jtol) :
    |ji-g.phase 0|+(n:ℝ)*82*jtol ≤ tol := by
  rw [Curve.phase_zero ho]
  have hm : (n:ℝ) ≤ 500 := by exact_mod_cast hn
  unfold jtol tol at *
  linarith only [hi,hm]

theorem Sum.marker (p : Sum g jf v) (ho : g.validRange) : |jf-g.phase 1| ≤ tol := by
  obtain ⟨n,hn,ji,hj,hp⟩ := p
  exact (hp.phase_error ho le_rfl le_rfl).trans (budget ho hn hj)

variable {f : ℝ → ℝ} {e : ℝ}

theorem Panels.error (p : Panels g n a b ji jf v) (ho : g.validRange)
    (hc : ContinuousOn f I) (he : Estimate g f e)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hv : |ji-g.phase a|+(n:ℝ)*82*jtol ≤ tol) :
    |(∫ s in a..b, f s)-v| ≤ (n:ℝ)*(2*e) := by
  have hj : 0 ≤ jtol := by unfold jtol; positivity
  induction p with
  | @one a b ji jf pj pr p =>
    have hs : Icc a b ⊆ I := Icc_subset_Icc ha hb
    have hd : Wide77.d a b ∈ I := by
      unfold Wide77.d
      constructor <;> linarith only [ha,hb,p.le]
    simp only [Nat.cast_one,one_mul] at hv ⊢
    apply Wide77.panel_error p.le p.cr (hc.mono hs)
    intro t ht
    exact he _ (hs (X_mem p.le ht)) _ hd _ _
      (by linarith only [p.phase_error ho ha hb ht,hv,hj]) (p.res t ht)
  | @add n m a b c ji jc jf v w p q ih ih' =>
    have hu := q.le.trans hb
    have hw := ha.trans p.le
    rw [Nat.cast_add] at hv
    have hp := ih ha hu (by linarith only [hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj])
    have hq := ih' hw hb (by linarith only [hv,p.phase_error ho ha hu])
    exact Wide77.panels_add ((hc.mono (Icc_subset_Icc ha hu)).intervalIntegrable_of_Icc p.le)
      ((hc.mono (Icc_subset_Icc hw hb)).intervalIntegrable_of_Icc q.le) hp hq

theorem Sum.error (p : Sum g jf v) (ho : g.validRange)
    (hc : ContinuousOn f I) (he : Estimate g f e) (hn : 0 ≤ e) :
    |v-(∫ s in (0:ℝ)..1, f s)| ≤ 1000*e := by
  obtain ⟨n,hm,ji,hj,hp⟩ := p
  have hh : (n:ℝ) ≤ 500 := by exact_mod_cast hm
  rw [abs_sub_comm]
  exact (hp.error ho hc he le_rfl le_rfl (budget ho hm hj)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hh hn])

end
end Early77.Verify

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace LowPhase
variable {F x y z s err : ℝ}

def phase (x z : ℝ) := (q*(1-x)-1)*(x/z)^Chart.m

lemma kin (F : ℝ) (hx : 0 < x) (hz : 0 < z) :
    kAt F x*(x/z)^Chart.m = kAt F z := by
  rw [Real.div_rpow hx.le hz.le,←mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos hz _).ne']
  rw [mul_comm (kAt _ x),mul_comm (kAt _ z),weight_eq F hx,weight_eq F hz]

private lemma kd (F : ℝ) (hx : 0 < x) :
    HasDerivAt (kAt F) (-(Chart.m*kAt F x/x)) x := by
  have h := (((Real.hasDerivAt_log hx.ne').const_sub F).const_mul Chart.m).exp
  convert h using 1
  unfold kAt
  ring

lemma rate (ht : Good F) (hx : 1/25 ≤ x) (hy : y ≤ Z F) (hxy : x ≤ y)
    (hk : kAt F x ≤ 20) :
    20*(y-x) ≤ kAt F x - kAt F y ∧ kAt F x - kAt F y ≤ 2*10^6*(y-x) := by
  rcases eq_or_lt_of_le hxy with rfl | ho
  · simp
  have hp : 0 < x := by linarith only [hx]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (kAt F)
    (fun z => -(Chart.m*kAt F z/z)) ho
    (fun _ hu => (kd F (hp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => kd F (hp.trans hu.1))
  have hlo := Body.k_lower ht (hp.trans hu.1) (hu.2.le.trans hy)
  have hhi := (Body.k_anti F hp hu.1.le).trans hk
  have hq : 20 ≤ Chart.m*kAt F u/u := (le_div_iff₀ (hp.trans hu.1)).mpr (by
    linarith only [Chart.m_bounds.1,mul_le_mul_of_nonneg_left hlo Chart.m_pos.le,hu.2,hy,ht.zl])
  have hr : Chart.m*kAt F u/u ≤ 2*10^6 := (div_le_iff₀ (hp.trans hu.1)).mpr (by
    linarith only [Chart.m_bounds.2,mul_le_mul_of_nonneg_left hhi Chart.m_pos.le,hu.1,hx])
  rw [eq_div_iff (sub_pos.mpr ho).ne'] at he
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hxy)],
         by linarith only [he,mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hxy)]⟩

lemma start (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err) :
    kAt F x ≤ 20 ∧ |kAt F x-(q*(1-x)-1)| ≤ 40*err := by
  have hz : 1/2 ≤ kAt F (Z F) := Body.k_lower ht ht.Zp le_rfl
  have hp : 0 < x := by linarith only [hx.1]
  have hh := kin F hp ht.Zp
  have hq : q*(1-x)-1 ≤ 13 := by linarith only [Peak77.q_bounds.2,mul_pos Peak77.Coords.q_pos hp]
  have hv : 1/40 ≤ (x/(Z F))^Chart.m := by
    have hm := mul_le_mul_of_nonneg_right hq
      (Real.rpow_nonneg (div_pos hp ht.Zp).le Chart.m)
    unfold phase at he
    linarith only [hz,(abs_le.mp he).1,hs,hm]
  have hu : |kAt F x-(q*(1-x)-1)| ≤ 40*err := by
    have hm := mul_le_mul_of_nonneg_left hv (abs_nonneg (kAt F x-(q*(1-x)-1)))
    have hd : (kAt F x-(q*(1-x)-1))*(x/(Z F))^Chart.m = kAt F (Z F)-phase x (Z F) := by
      rw [sub_mul,hh];rfl
    rw [abs_sub_comm,←hd,abs_mul,abs_of_nonneg (Real.rpow_nonneg (div_pos hp ht.Zp).le Chart.m)] at he
    linarith only [hm,he]
  exact ⟨by linarith only [(abs_le.mp hu).2,hq,hs],hu⟩

lemma near (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err) : |x-a F| ≤ 40*err := by
  obtain ⟨hk,hd⟩ := start ht hx hs he
  have hq : q ≤ 19 := by linarith only [Peak77.q_bounds.2]
  rcases le_total x (a F) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hh := (rate ht hx.1 ht.lower.le h hk).1
    linarith only [hh,(abs_le.mp hd).2,ht.turns.lo,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hlo : 1/25 ≤ a F := by linarith only [ht.small]
    have hi : kAt F (a F) ≤ 20 := (Body.k_upper ht le_rfl).trans (by norm_num)
    have hh := (rate ht hlo hx.2 h hi).1
    linarith only [hh,(abs_le.mp hd).1,ht.turns.lo,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)]


lemma osc (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F)) (hy : y ∈ Icc (1/25:ℝ) (Z F))
    (hx' : kAt F x ≤ 20) (hy' : kAt F y ≤ 20) :
    |kAt F x-kAt F y| ≤ 2*10^6*|x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm (kAt F x),abs_sub_comm x]
    exact this hy hx hy' hx' (le_of_not_ge h)
  have hv := rate ht hx.1 hy.2 h hx'
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (show 0 ≤ kAt F x-kAt F y by linarith only [hv.1,h])]
  linarith only [hv.2]

lemma transfer (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F)) (hs : err ≤ 1/10)
    (he : |phase x (Z F)-kAt F (Z F)| ≤ err)
    (hz : z ∈ Icc x (Z F)) (hy : y ∈ Icc (a F) (Z F)) (hd : |z-y| ≤ 40*err) :
    |phase x z-kAt F y| ≤ 10^8*err := by
  obtain ⟨hk,hv⟩ := start ht hx hs he
  have hp : 0 < x := by linarith only [hx.1]
  have hq : 0 < z := hp.trans_le hz.1
  have hb : |(x/z)^Chart.m| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (div_pos hp hq) _)]
    exact Real.rpow_le_one (div_pos hp hq).le ((div_le_one hq).mpr hz.1) Chart.m_pos.le
  have hu : |phase x z-kAt F z| ≤ 40*err := by
    rw [phase,← kin F hp hq,←sub_mul,abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hv
  have hh := osc ht (x:=z) (y:=y) ⟨hx.1.trans hz.1,hz.2⟩
    ⟨by linarith only [ht.small,hy.1],hy.2⟩ ((Body.k_anti F hp hz.1).trans hk)
    ((Body.k_upper ht hy.1).trans (by norm_num))
  have hn := (abs_nonneg _).trans he
  linarith only [hn,hd,hu,hh,abs_sub_le (phase x z) (kAt F z) (kAt F y)]

end LowPhase

end
end Early77

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace LowPhase
open Cap75 (PairBound)
open Verify
variable {F s z y d j v f h h' : ℝ}

private lemma hpair (hz : PairBound (1/10^80) 1 z y) :
    PairBound (1/10^80) (10^6) (H₂ z) (H₂ y) := by
  open Late77.ArcSize in
  have he : (0:ℝ) ≤ 1/10^80 := by positivity
  have ha := PairBound.equal he (prod m1 a3_size)
  have hb := PairBound.equal he (prod m_size a4_size)
  have hc := PairBound.equal he (prod m2 a5_size)
  unfold H₂ Quartic77.Fixed.Dyadic.ChordForm.H
  rw [pow_two z,pow_two y]
  exact ((ha.add (hb.mul hz)).add (hc.mul (hz.mul hz))).mono he (by norm_num)

/-- The moment includes a factor of the parameter. This controls the square
root error linearly, even at the turning point where the radical vanishes. -/
lemma weighted (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) (hy : y=lowZ F s)
    (hz : |z-y| ≤ 1/10^90) (hj : |j-kAt F y| ≤ 1/10^90)
    (hp : Turn s z h j v f) :
    PairBound (1/10^80) 4 (s^2*v) (s*uAbs F y) := by
  have hm : y ∈ Icc (a F) (Z F) := hy.symm ▸ Body.low_mem ht hs
  have hpos := ht.turns.pos.trans_le hm.1
  have hu := (Body.u_le_e F y).trans (Body.ue_upper hpos.le)
  have hl : 2/10*s ≤ uAbs F y := hy.symm ▸ ht.low_u hs
  have ho : 0 ≤ uAbs F y := Real.sqrt_nonneg _
  have hv : 0 ≤ s*v := mul_nonneg hs.1 hp.vp
  have hq : |q*(z-y)| ≤ 13*(1/10^90:ℝ) := Late77.ArcSize.prod
    (by rw [abs_of_pos Peak77.Coords.q_pos]; linarith only [Peak77.q_bounds.2]) hz
  have hsqr : delta*(uAbs F y)^2 = q*(1-y)-1-kAt F y := by
    have hn := ht.u_nonneg ⟨hm.1,hm.2.trans (ht.ZY.trans ht.upper).le⟩
    rw [uAbs,Real.sq_sqrt (div_nonneg hn Quartic77.Fixed.Dyadic.ChordForm.delta_pos.le),
      mul_div_cancel₀ _ Quartic77.Fixed.Dyadic.ChordForm.delta_pos.ne']
  have hr : |delta*(s*v+uAbs F y)*(s*v-uAbs F y)| ≤ 1/10^85 := by
    have hh := abs_le.mp hp.u
    unfold tol at hh
    rw [abs_le]
    constructor <;> linarith only [hsqr,hh.1,hh.2,(abs_le.mp hq).1,(abs_le.mp hq).2,
      (abs_le.mp hj).1,(abs_le.mp hj).2]
  have hd : s ≤ delta*(s*v+uAbs F y) := by
    have hh := mul_le_mul_of_nonneg_right PK77.delta_range.1.le (add_nonneg hv ho)
    linarith only [hh,hv,hl,hs.1]
  have he : |s^2*v-s*uAbs F y| ≤ 1/10^85 := by
    rw [show s^2*v-s*uAbs F y = s*(s*v-uAbs F y) by ring,abs_mul,abs_of_nonneg hs.1]
    rw [abs_mul,abs_of_nonneg (hs.1.trans hd)] at hr
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hr
  have hb : |s*uAbs F y| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg hs.1 ho)]
    exact (mul_le_of_le_one_left ho hs.2).trans hu
  exact ⟨by linarith only [he,hb,abs_sub_abs_le_abs_sub (s^2*v) (s*uAbs F y)],
    hb.trans (by norm_num),he.trans (by norm_num)⟩

lemma point (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) (hy : y=lowZ F s)
    (hz : |z-y| ≤ 1/10^90) (hj : |j-kAt F y| ≤ 1/10^90)
    (hh : PairBound (1/10^80) 1 h (d*(Z F-a F))) (hp : Turn s z h j v f) :
    |f-d*Dlo F s| ≤ 1/10^54 := by
  have hm : y ∈ Icc (a F) (Z F) := hy.symm ▸ Body.low_mem ht hs
  have hpos := ht.turns.pos.trans_le hm.1
  have hlo := Body.k_lower ht hpos hm.2
  have hhi := Body.k_upper ht hm.1
  have hzp : PairBound (1/10^80) 1 z y := by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,hz.trans (by norm_num)⟩
    · linarith only [hpos,(abs_le.mp hz).1]
    · linarith only [hm.2,ht.zl,(abs_le.mp hz).2]
    · rw [abs_of_pos hpos]; linarith only [hm.2,ht.zl]
  have hjp : PairBound (1/10^80) 20 j (kAt F y) := by
    refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,hj.trans (by norm_num)⟩
    · linarith only [hlo,(abs_le.mp hj).1]
    · linarith only [hhi,(abs_le.mp hj).2]
    · rw [abs_of_pos (Peak77.Nominal.kAt_pos ..)]; linarith only [hhi]
  have he : (0:ℝ) ≤ 1/10^80 := by positivity
  have h1 := ((((hzp.mul hzp).mul hjp).mul (PairBound.equal he hp.bound)).close)
  have h2 := ((hh.mul (weighted ht hs hy hz hj hp)).mul (hpair hzp)).close
  have h3 := abs_le.mp hp.val
  unfold tol at h3
  have hl : 1/1000 ≤ y^2*kAt F y := by
    nlinarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg y),ht.small,hm.1]
  have heq : (y^2*kAt F y)*(d*Dlo F s) = 4*(d*(Z F-a F))*(s*uAbs F y)*H₂ y := by
    rw [Dlo,←hy,uD]
    field_simp [hpos.ne',(Peak77.Nominal.kAt_pos F y).ne']
  have he' : |(y^2*kAt F y)*(f-d*Dlo F s)| ≤ 1/10^60 := by
    rw [mul_sub,heq,abs_le]
    constructor <;> linarith only [h3.1,h3.2,(abs_le.mp h1).1,(abs_le.mp h1).2,
      (abs_le.mp h2).1,(abs_le.mp h2).2]
  rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hl)] at he'
  linarith only [he',mul_le_mul_of_nonneg_right hl (abs_nonneg (f-d*Dlo F s))]

end LowPhase

end
end Early77

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Verify
variable {F x jf v : ℝ}

private lemma phase_eq (F x s : ℝ) : (lowC F x).phase s = LowPhase.phase x ((lowC F x).z s) := by
  simp [Curve.phase,lowC,Curve.z,Curve.m,Curve.rise,LowPhase.phase]

private lemma low_estimate (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F))
    (hmark : |LowPhase.phase x (Z F)-kAt F (Z F)| ≤ 1/10^100) :
    Estimate (lowC F x) (Dlo F) (1/10^54) := by
  have herr : (1:ℝ)/10^100 ≤ 1/10 := by norm_num
  have hg := LowPhase.near ht hx herr hmark
  intro s hs d hd j f hj hp
  obtain ⟨v,hp⟩ := hp
  let z := (lowC F x).z s
  have ht' : s^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩
  have hm : z ∈ Icc x (Z F) := by
    change x+(Z F-x)*s^2 ∈ Icc x (Z F)
    exact Body.mix_mem (v:=fun _ => x) (w:=Z) hx.2 ht'
  have hz : |z-lowZ F s| ≤ 40*(1/10^100:ℝ) := by
    have hh : z-lowZ F s = (x-a F)*(1-s^2) := by
      unfold z lowZ lowC Curve.z Curve.gap
      dsimp
      ring
    rw [hh,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [ht'.1])).trans hg
  have hj' : |j-kAt F (lowZ F s)| ≤ 1/10^90 := by
    rw [phase_eq] at hj
    change |j-LowPhase.phase x z| ≤ tol at hj
    unfold tol at hj
    have hh := LowPhase.transfer ht hx herr hmark hm (Body.low_mem ht hs) hz
    linarith only [abs_sub_le j (LowPhase.phase x z) (kAt F (lowZ F s)),hj,hh]
  have hab : Cap75.PairBound (1/10^80) 1 (d*(Z F-x)) (d*(Z F-a F)) := by
    have aux (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ Z F) : |d*(Z F-t)| ≤ 1 := by
      have hu := sub_nonneg.mpr h₂
      rw [abs_of_nonneg (mul_nonneg hd.1 hu)]
      linarith only [mul_le_of_le_one_left hu hd.2,h₁,ht.zl]
    refine ⟨aux x (by linarith only [hx.1]) hx.2,aux _ ht.turns.pos.le ht.lower.le,?_⟩
    rw [show d*(Z F-x)-d*(Z F-a F) = d*(a F-x) by ring,abs_mul,abs_of_nonneg hd.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd.2).trans (hg.trans (by norm_num))
  exact LowPhase.point ht hs rfl (hz.trans (by norm_num)) hj' hab hp

theorem Sum.low_error (p : Sum (lowC F x) jf v) (ht : Good F) (hx : x ∈ Icc (1/25:ℝ) (Z F))
    (he : |jf-(-K (l F))| ≤ tol) : |v-low F| ≤ 1/10^49 := by
  have ho : (lowC F x).validRange := ⟨(by linarith only [hx.1] : (1:ℝ)/40 ≤ x),hx.2⟩
  have hmark : |LowPhase.phase x (Z F)-kAt F (Z F)| ≤ 1/10^100 := by
    have hp := p.marker ho
    have hw : (lowC F x).z 1 = Z F := by simp [Curve.z,Curve.gap,lowC]
    rw [phase_eq,hw,abs_sub_comm] at hp
    rw [←ht.kAt_Z] at he
    unfold tol at he hp
    linarith only [hp,he,abs_sub_le (LowPhase.phase x (Z F)) jf (kAt F (Z F))]
  have hc : ContinuousOn (Dlo F) (Icc (0:ℝ) 1) := by
    intro s hs
    have h : ContinuousAt (lowZ F) s := by unfold lowZ;fun_prop
    have hu := Peak77.Nominal.uD_cont F (ht.turns.pos.trans_le (Body.low_mem ht hs).1)
    exact ((continuousAt_const.mul continuousAt_id).mul (hu.comp h)).continuousWithinAt
  exact (p.error ho hc (low_estimate ht hx hmark) (by norm_num)).trans (by norm_num)

end Verify

end
end Early77
