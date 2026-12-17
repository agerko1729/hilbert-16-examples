import Quartic75.Exterior.PEPanelData
import Quartic75.Center.WCDensityRule
import Quartic75.Flow.LMEnergyBase

/-! # Error propagation along the ordered early-peak panels -/
namespace PeakEarly.Verify
open Quartic75 Set
noncomputable section
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Icc (-1:ℝ) 1

variable {g : Curve} {s t a b ji jf v : ℝ} {n : ℕ} {pj pr : ℝ → ℝ}

namespace Curve

theorem z_der (g : Curve) (s : ℝ) : HasDerivAt g.z (g.dz s) s := by
  have hh := ((hasDerivAt_id' s).const_mul g.gap).const_add g.lo
  have hl : HasDerivAt (fun z => g.lo+g.gap*z^2) (2*g.gap*s) s := by
    apply ((((hasDerivAt_id' s).pow 2).const_mul g.gap).const_add g.lo).congr_deriv
    ring
  have hu : HasDerivAt g.line g.gap s := hh.congr_deriv (mul_one _)
  rcases g with ⟨k,l,r,u⟩
  cases k <;> first | exact hl | exact hu | exact hasDerivAt_const s 1

private theorem ordered_z (ho : g.ordered) (hs : s ∈ I) (ht : t ∈ I) (hle : s ≤ t) :
    1/20 ≤ g.z s ∧ (if g.rise then g.z s ≤ g.z t else g.z t ≤ g.z s) := by
  have up {l r u v : ℝ} (h : 1/20 ≤ l ∧ l ≤ r) (hu : 0 ≤ u) (hv : u ≤ v) :
      1/20 ≤ l+(r-l)*u ∧ l+(r-l)*u ≤ l+(r-l)*v := by
    exact ⟨h.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.2) hu)),
      add_le_add_right (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr h.2)) l⟩
  have dn {l r : ℝ} (h : 1/20 ≤ r ∧ r ≤ l) :
      1/20 ≤ l+(r-l)*s ∧ l+(r-l)*t ≤ l+(r-l)*s := by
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

theorem z_lower (ho : g.ordered) (hs : s ∈ I) : 1/20 ≤ g.z s :=
  (ordered_z ho hs hs le_rfl).1

theorem z_pos (ho : g.ordered) (hs : s ∈ I) : 0 < g.z s :=
  (by norm_num : (0:ℝ) < 1/20).trans_le (z_lower ho hs)

/-- This factor transports the phase without dividing by its initial value. -/
def factor (g : Curve) (s t : ℝ) := Real.exp (g.m*(Real.log (g.z s)-Real.log (g.z t)))

theorem factor_size (ho : g.ordered) (hs : s ∈ I) (ht : t ∈ I) (hle : s ≤ t) :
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

theorem phase_eq (ho : g.ordered) (hs : s ∈ I) : g.phase s = g.start*g.factor 0 s := by
  have hu := z_pos ho (show (0:ℝ) ∈ I by norm_num)
  have hv := z_pos ho hs
  rw [phase,factor,Real.rpow_def_of_pos (div_pos hu hv),Real.log_div hu.ne' hv.ne',mul_comm _ g.m]

theorem phase_zero (ho : g.ordered) : g.phase 0 = g.start := by
  rw [phase_eq ho (by norm_num),factor,sub_self,mul_zero,Real.exp_zero,mul_one]

theorem transport (ho : g.ordered) (hs : s ∈ I) (ht : t ∈ I) :
    g.phase s*g.factor s t = g.phase t := by
  rw [phase_eq ho hs,phase_eq ho ht,mul_assoc,factor,factor,factor,←Real.exp_add]
  congr 2
  ring
end Curve

/-- Integrate the ODE residual against a positive factor of norm at most one. -/
theorem Panel.phase_error (p : Panel g a b ji jf pj pr) (ho : g.ordered)
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ J) :
    |pj t-g.phase (X a b t)| ≤ |ji-g.phase a|+41*jtol := by
  let Z := X a b
  let M := fun s => g.factor (Z s) (Z t)
  let R := fun s => (g.z (Z s)*deriv pj s+g.m*g.dz (Z s)*WideChord.d a b*pj s)/g.z (Z s)*M s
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
    have hZ : HasDerivAt (fun u => g.z (Z u)) (g.dz (Z s)*WideChord.d a b) s :=
      (g.z_der (Z s)).comp s (X_der a b s)
    have hM := (((hZ.log hz).sub_const (Real.log (g.z (Z t)))).const_mul g.m).exp
    apply HasDerivAt.hasDerivWithinAt
    apply ((p.dj s).hasDerivAt.mul hM).congr_deriv
    unfold R M Curve.factor
    field_simp
  have he (s : ℝ) (hs : s ∈ Icc (-1:ℝ) t) : ‖R s‖ ≤ 20*jtol := by
    change |R s| ≤ _
    exact (Cap75.Geom.prod (Cap75.Geom.divide (p.ode s (sub hs))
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

theorem Panels.phase_error (p : Panels g n a b ji jf v) (ho : g.ordered)
    (ha : 0 ≤ a) (hb : b ≤ 1) :
    |jf-g.phase b| ≤ |ji-g.phase a|+(n:ℝ)*42*jtol := by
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

private theorem budget (ho : g.ordered) (hn : n ≤ 500) (hi : |ji-g.start| ≤ jtol) :
    |ji-g.phase 0|+(n:ℝ)*42*jtol ≤ tol := by
  rw [Curve.phase_zero ho]
  have hm : (n:ℝ) ≤ 500 := by exact_mod_cast hn
  unfold jtol tol at *
  linarith only [hi,hm]

theorem Sum.marker (p : Sum g jf v) (ho : g.ordered) : |jf-g.phase 1| ≤ tol := by
  obtain ⟨n,hn,ji,hj,hp⟩ := p
  exact (hp.phase_error ho le_rfl le_rfl).trans (budget ho hn hj)

variable {f : ℝ → ℝ} {e : ℝ}

theorem Panels.error (p : Panels g n a b ji jf v) (ho : g.ordered)
    (hc : ContinuousOn f I) (he : Estimate g f e)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hv : |ji-g.phase a|+(n:ℝ)*42*jtol ≤ tol) :
    |(∫ s in a..b, f s)-v| ≤ (n:ℝ)*(2*e) := by
  have hj : 0 ≤ jtol := by unfold jtol; positivity
  induction p with
  | @one a b ji jf pj pr p =>
    have hs : Icc a b ⊆ I := Icc_subset_Icc ha hb
    have hd : WideChord.d a b ∈ I := by
      unfold WideChord.d
      constructor <;> linarith only [ha,hb,p.le]
    simp only [Nat.cast_one,one_mul] at hv ⊢
    apply WideChord.panel_error p.le p.cr (hc.mono hs)
    intro t ht
    exact he _ (hs (X_mem p.le ht)) _ hd _ _
      (by linarith only [p.phase_error ho ha hb ht,hv,hj]) (p.res t ht)
  | @add n m a b c ji jc jf v w p q ih ih' =>
    have hu := q.le.trans hb
    have hw := ha.trans p.le
    rw [Nat.cast_add] at hv
    have hp := ih ha hu (by linarith only [hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hj])
    have hq := ih' hw hb (by linarith only [hv,p.phase_error ho ha hu])
    exact WideChord.panels_add ((hc.mono (Icc_subset_Icc ha hu)).intervalIntegrable_of_Icc p.le)
      ((hc.mono (Icc_subset_Icc hw hb)).intervalIntegrable_of_Icc q.le) hp hq

theorem Sum.error (p : Sum g jf v) (ho : g.ordered)
    (hc : ContinuousOn f I) (he : Estimate g f e) (hn : 0 ≤ e) :
    |v-(∫ s in (0:ℝ)..1, f s)| ≤ 1000*e := by
  obtain ⟨n,hm,ji,hj,hp⟩ := p
  have hh : (n:ℝ) ≤ 500 := by exact_mod_cast hm
  rw [abs_sub_comm]
  exact (hp.error ho hc he le_rfl le_rfl (budget ho hm hj)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hh hn])

#print axioms Sum.marker
#print axioms Sum.error
end
end PeakEarly.Verify
