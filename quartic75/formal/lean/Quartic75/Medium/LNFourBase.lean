import Quartic75.Medium.LNScalar
import Quartic75.Medium.LNNominalSigns
import Quartic75.Medium.LNCount
import Quartic75.Flow.LMData

/-!
# The four fixed points and their physical cycle images

Both angular equations have the same limiting integral. This module
transfers the four brackets to either actual return and records where
the associated physical trajectories lie.
-/

namespace Mid75
noncomputable section
open Quartic75 Dynamics Set Filter
open scoped Topology
set_option autoImplicit false

namespace Scalar
variable {H : Bool → ℝ → ℝ → ℝ}

/-- The unique fixed point in a prescribed closed window. -/
structure Fixed (W : WindowData) (H : Bool → ℝ → ℝ → ℝ) (j : Fin 4) (x : ℝ) : Prop where
  window : x ∈ Ioo (W.lo j) (W.hi j)
  fixed : ret H x = x
  strict : HasStrictDerivAt (ret H) (deriv (ret H) x) x
  pos : 0 < deriv (ret H) x
  ne : deriv (ret H) x ≠ 1
  unique : ∀ y ∈ Icc (W.lo j) (W.hi j), ret H y = y → y = x

theorem Fixed.mem {W : WindowData} {j : Fin 4} {x : ℝ} (hx : Fixed W H j x) : x ∈ launch :=
  W.launch (Ioo_subset_Icc_self hx.window)

theorem fixed_points (W : WindowData) (C : Bounds H) (he : ∀ x ∈ launch, nominal H x = Nominal.test x) :
    ∃ q : Fin 4 → ℝ, Function.Injective q ∧ ∀ j, Fixed W H j (q j) := by
  have hd (x) (hx : x ∈ launch) := (disp_smooth C hx).differentiableAt_one
  have h₀ (x) (hx : x ∈ launch) : |disp H x - Nominal.test x| ≤ 1/10^400 := by
    rw [← he x hx, ← one_div_pow]
    exact (value_error C hx).le
  have h₁ (x) (hx : x ∈ launch) : |deriv (disp H) x - deriv Nominal.test x| ≤ 1/10^400 := by
    have hn : nominal H =ᶠ[𝓝 x] Nominal.test := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) he
    rw [← hn.deriv_eq, ← one_div_pow]
    exact (slope_error C hx).le
  choose q hw hz hs hu using W.stable_window hd h₀ h₁
  have ha : StrictMono q := fun j k hjk => (hw j).2.trans ((W.separated hjk).trans (hw k).1)
  refine ⟨q,ha.injective,?_⟩
  intro j
  have hm : q j ∈ launch := W.launch (Ioo_subset_Icc_self (hw j))
  have hq : ret H (q j) = q j := by
    have h := (div_eq_iff rho_pos.ne').mp (hz j)
    exact sub_eq_zero.mp (h.trans (zero_mul _))
  refine ⟨hw j,hq,(ret_smooth C hm).hasStrictDerivAt (by norm_num),ret_pos C hm,?_,?_⟩
  · intro hz'
    apply hs j
    rw [(disp_deriv C hm).deriv, ← (ret_deriv C hm).deriv,hz',sub_self,zero_div]
  · intro x hx he'
    apply hu j x hx
    rw [disp,he',sub_self,zero_div]

end Scalar

/-- The upper and lower section marks have slightly different origins
    for their common scaled deficit coordinate. -/
def cutEnergy (above : Bool) (h : ℝ) :=
  Chart.T + eps * Real.log (if above then eta else eps) - a^2*h

private theorem offset_small (above : Bool) :
    -a^2 ≤ eps * Real.log (if above then eta else eps) ∧
      eps * Real.log (if above then eta else eps) ≤ 0 := by
  let e := if above then eta else eps
  have he : eps ≤ e ∧ e ≤ eta := by
    cases above
    · exact ⟨le_rfl,eps_le_eta⟩
    · exact ⟨eps_le_eta,le_rfl⟩
  have ht : eta ≤ 1/10^12 := by
    have h := pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (show (1/100:ℝ) ≤ 1 by norm_num)) (by decide : 1 ≤ 100)
    rw [pow_one] at h
    exact (eta_small.le.trans h).trans (tiny_le 12 (by decide))
  have hlog : -(5*10^8) ≤ Real.log eps := by
    rw [eps_power,Real.log_pow]
    have hd := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1/10)
    norm_num at hd ⊢
    linarith only [hd]
  have hu := Real.log_nonpos (eps_pos.le.trans he.1) (he.2.trans (ht.trans (by norm_num)))
  have hl := hlog.trans (Real.log_le_log eps_pos he.1)
  refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos eps_pos.le hu⟩
  have ha : eps ≤ 1/10^12 * a^2 := (div_le_iff₀ (pow_pos a_pos _)).mp ht
  change -a^2 ≤ eps * Real.log e
  linarith only [ha,sq_nonneg a,mul_le_mul_of_nonneg_left hl eps_pos.le]

/-- Strict separation from the fourteen cycles at the original scale. -/
theorem energy_range {above : Bool} {h E : ℝ} (hh : h ∈ Scalar.launch)
    (he : |E - cutEnergy above h| ≤ a^2*tiny) :
    E ∈ Ioo (Chart.T-40*a^2) (Chart.T-40*Cap75.a^2) := by
  have ha := pow_pos a_pos 2
  have ht := mul_le_mul_of_nonneg_left (tiny_le 3 (by decide)) ha.le
  have hl := mul_lt_mul_of_pos_left hh.1 ha
  have hr := mul_lt_mul_of_pos_left hh.2 ha
  obtain ⟨ho,ho'⟩ := offset_small above
  rw [cutEnergy,abs_le] at he
  have hsmall : 40*Cap75.a^2 ≤ a^2/1000 := by
    have hua := pow_le_pow_left₀ Cap75.a_pos.le Cap75.a_bounds.2.le 2
    rw [a]
    linarith only [hua]
  constructor <;> linarith only [he.1,he.2,ho,ho',hl,hr,ht,ha,hsmall]

/-- Geometric data for each image in the physical plane. -/
structure CutImage (W : WindowData) (above : Bool) (j : Fin 4) (Γ : Set Plane) : Prop where
  cycle : Γ ∈ hyperbolicCycles field
  side : ∀ p ∈ Γ, (if above then 0 < p.2 else p.2 < 0) ∧ 0 < Chart.ellipse p
  near : ∃ p ∈ Γ, |Chart.L p| < eps^2
  window : ∃ h ∈ Ioo (W.lo j) (W.hi j),
    (∃ p ∈ Γ, Chart.energy p = cutEnergy above h) ∧
    ∀ p ∈ Γ, |Chart.energy p - cutEnergy above h| ≤ a^2*tiny

theorem CutImage.energy {W : WindowData} {above : Bool} {j : Fin 4} {Γ : Set Plane} (c : CutImage W above j Γ)
    {p : Plane} (hp : p ∈ Γ) : Chart.energy p ∈ Ioo (Chart.T-40*a^2) (Chart.T-40*Cap75.a^2) := by
  obtain ⟨h,hh,_,he⟩ := c.window
  exact energy_range (W.launch (Ioo_subset_Icc_self hh)) (he p hp)

/-- A single band realizes the four distinct cycle images, in either
    time direction. The image retains its section mark and side. -/
theorem cut_images (W : WindowData) {H : Bool → ℝ → ℝ → ℝ} (C : Scalar.Bounds H)
    (he : ∀ x ∈ Scalar.launch, Scalar.nominal H x = Nominal.test x)
    (B : Band field Scalar.launch (Scalar.ret H)) (above : Bool)
    (mark : ∀ x ∈ Scalar.launch, Chart.energy (B.line.mark x) = cutEnergy above x)
    (side : ∀ x hx t, t ∈ Icc 0 (B.segment x hx).T →
      (if above then 0 < ((B.segment x hx).path t).2 else ((B.segment x hx).path t).2 < 0) ∧
      0 < Chart.ellipse ((B.segment x hx).path t))
    (close : ∀ x hx t, t ∈ Icc 0 (B.segment x hx).T →
      |Chart.energy ((B.segment x hx).path t) - Chart.energy (B.line.mark x)| ≤ a^2*tiny)
    (near : ∀ x hx, ∃ t ∈ Ioo 0 (B.segment x hx).T, |Chart.L ((B.segment x hx).path t)| < eps^2) :
    ∃ w : Fin 4 → Set Plane, Function.Injective w ∧ ∀ j, CutImage W above j (w j) ∧
      ∃ q, ∃ hq : Scalar.Fixed W H j q, w j = (B.segment q hq.mem).trace := by
  obtain ⟨q,hq,hf⟩ := Scalar.fixed_points W C he
  obtain ⟨w,hw,hm⟩ := band_traces B q hq (fun j =>
    ⟨(hf j).mem,(hf j).fixed,_,(hf j).strict,(hf j).pos,(hf j).ne⟩)
  refine ⟨w,hw,?_⟩
  intro j
  obtain ⟨hcycle,heq⟩ := hm j
  refine ⟨⟨hcycle,?_,?_,?_⟩,q j,hf j,heq⟩
  · rw [heq]
    rintro _ ⟨t,ht,rfl⟩
    exact side _ (hf j).mem t ⟨ht.1,ht.2.le⟩
  · rw [heq]
    obtain ⟨t,ht,hl⟩ := near _ (hf j).mem
    exact ⟨_,⟨t,⟨ht.1.le,ht.2⟩,rfl⟩,hl⟩
  · rw [heq]
    refine ⟨q j,(hf j).window,⟨_,B.mark_mem (hf j).mem (hf j).fixed,mark _ (hf j).mem⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    rw [← mark _ (hf j).mem]
    exact close _ (hf j).mem t ⟨ht.1,ht.2.le⟩

#print axioms Scalar.fixed_points
#print axioms CutImage.energy
#print axioms cut_images

end
end Mid75

