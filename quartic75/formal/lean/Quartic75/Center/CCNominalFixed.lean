import Quartic75.Center.CCScalar
import Quartic75.Center.CCNominalSigns
import Quartic75.Flow.LMCount
import Quartic75.Medium.LNData

/-!
# Fixed points and their physical cycle images

Both angular equations have the same limiting integral. This module
transfers the signed brackets to either actual return and records where
the associated physical trajectories lie.
-/

namespace Center75
noncomputable section
open Quartic75 Dynamics Set Filter
open scoped Topology
set_option autoImplicit false
variable {n : ℕ}

namespace Scalar
variable {H : Bool → ℝ → ℝ → ℝ}

/-- The unique fixed point in a prescribed closed window. -/
structure Fixed (W : WindowData n) (H : Bool → ℝ → ℝ → ℝ) (j : Fin n) (x : ℝ) : Prop where
  window : x ∈ Ioo (W.lo j) (W.hi j)
  fixed : ret H x = x
  strict : HasStrictDerivAt (ret H) (deriv (ret H) x) x
  pos : 0 < deriv (ret H) x
  ne : deriv (ret H) x ≠ 1
  unique : ∀ y ∈ Icc (W.lo j) (W.hi j), ret H y = y → y = x

theorem Fixed.mem {W : WindowData n} {j : Fin n} {x : ℝ} (hx : Fixed W H j x) : x ∈ launch :=
  W.launch (Ioo_subset_Icc_self hx.window)

theorem fixed_points (W : WindowData n) (C : Bounds H) (he : ∀ x ∈ launch, nominal H x = Nominal.test x) :
    ∃ q : Fin n → ℝ, Function.Injective q ∧ ∀ j, Fixed W H j (q j) := by
  have hd (x) (hx : x ∈ launch) := (disp_smooth C hx).differentiableAt_one
  have h₀ (x) (hx : x ∈ launch) : |disp H x - Nominal.test x| ≤ 1/G := by
    rw [← he x hx]
    exact value_error_le C hx
  have h₁ (x) (hx : x ∈ launch) : |deriv (disp H) x - deriv Nominal.test x| ≤ 1/G := by
    have hn : nominal H =ᶠ[𝓝 x] Nominal.test := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) he
    rw [← hn.deriv_eq]
    exact slope_error_le C hx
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

/-- Both angular charts use the same physical energy at each mark. -/
def cutEnergy (h : ℝ) := Chart.T + eps * Real.log eps - h

/-- Strict separation from the twenty-two cycles at the two smaller scales. -/
theorem energy_range {h E : ℝ} (hh : h ∈ Scalar.launch) (he : |E - cutEnergy h| ≤ tiny) :
    E ∈ Ioo (Chart.T-53) (Chart.T-40*Mid75.a^2) := by
  have ht := tiny_le 3 (by decide)
  have heps : eps ≤ 1 :=
    eps_small.le.trans (pow_le_one₀ tiny_pos.le (tiny_small.trans (by norm_num)))
  have hu := mul_nonpos_of_nonneg_of_nonpos eps_pos.le (Real.log_nonpos eps_pos.le heps)
  have hl := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos eps_pos) eps_pos.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ eps_pos.ne'] at hl
  rw [cutEnergy,abs_le] at he
  have hs : 40 * Mid75.a^2 < 1/1000 := by norm_num [Mid75.a]
  constructor <;> linarith only [he.1,he.2,hh.1,hh.2,hl,hu,ht,hs,eps_pos]

/-- Geometric data for each image in the physical plane. -/
structure CutImage (W : WindowData n) (above : Bool) (j : Fin n) (Γ : Set Plane) : Prop where
  cycle : Γ ∈ hyperbolicCycles field
  side : ∀ p ∈ Γ, (if above then 0 < p.2 else p.2 < 0) ∧ 0 < Chart.ellipse p
  near : ∃ p ∈ Γ, |Chart.L p| < eps^2
  window : ∃ h ∈ Ioo (W.lo j) (W.hi j),
    (∃ p ∈ Γ, Chart.energy p = cutEnergy h) ∧
    ∀ p ∈ Γ, |Chart.energy p - cutEnergy h| ≤ tiny

theorem CutImage.energy {W : WindowData n} {above : Bool} {j : Fin n} {Γ : Set Plane} (c : CutImage W above j Γ)
    {p : Plane} (hp : p ∈ Γ) : Chart.energy p ∈ Ioo (Chart.T-53) (Chart.T-40*Mid75.a^2) := by
  obtain ⟨h,hh,_,he⟩ := c.window
  exact energy_range (W.launch (Ioo_subset_Icc_self hh)) (he p hp)

/-- A single band realizes the distinct cycle images, in either
    time direction. The image retains its section mark and side. -/
theorem cut_images (W : WindowData n) {H : Bool → ℝ → ℝ → ℝ} (C : Scalar.Bounds H)
    (he : ∀ x ∈ Scalar.launch, Scalar.nominal H x = Nominal.test x)
    (B : Band field Scalar.launch (Scalar.ret H)) (above : Bool)
    (mark : ∀ x ∈ Scalar.launch, Chart.energy (B.line.mark x) = cutEnergy x)
    (side : ∀ x hx t, t ∈ Icc 0 (B.segment x hx).T →
      (if above then 0 < ((B.segment x hx).path t).2 else ((B.segment x hx).path t).2 < 0) ∧
      0 < Chart.ellipse ((B.segment x hx).path t))
    (close : ∀ x hx t, t ∈ Icc 0 (B.segment x hx).T →
      |Chart.energy ((B.segment x hx).path t) - Chart.energy (B.line.mark x)| ≤ tiny)
    (near : ∀ x hx, ∃ t ∈ Ioo 0 (B.segment x hx).T, |Chart.L ((B.segment x hx).path t)| < eps^2) :
    ∃ w : Fin n → Set Plane, Function.Injective w ∧ ∀ j, CutImage W above j (w j) ∧
      ∃ q, ∃ hq : Scalar.Fixed W H j q, w j = (B.segment q hq.mem).trace := by
  obtain ⟨q,hq,hf⟩ := Scalar.fixed_points W C he
  obtain ⟨w,hw,hm⟩ := Cap75.band_traces B q hq (fun j =>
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
end Center75


