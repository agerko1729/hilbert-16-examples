import Quartic75.Flow.LMNominalGraph
import Quartic75.Flow.LMNominalSigns
import Quartic75.Flow.LMTheta

/-! # The nominal angular integral and seven stable simple zeros -/

noncomputable section
namespace Cap75.Nominal
open Set Filter
open scoped Topology
set_option autoImplicit false

variable {h : ℝ}

private def graph (hh : h ∈ Ioo (1/1000:ℝ) 40) : Graph h where
  r := fun s => R false s h
  g := stretch false
  smooth s := (R_smooth (b := false) (s := s) hh).comp
    (f := fun z : ℝ => (z,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  smooth_g y := ((stretch_smooth false).of_le (by norm_num)).contDiffAt
  mem s := by
    obtain ⟨hl,hr⟩ := R_mem (b := false) (s := s) hh
    exact ⟨lt_trans (by norm_num) hl,hr.le⟩
  closed := by simpa only [zero_add] using R_period (b := false) (s := 0) hh
  cube := stretch_nominal
  level s := by
    simpa only [A,et,Bool.false_eq_true,if_false,zero_mul,add_zero]
      using A_R (b := false) (s := s) hh

private theorem H_curve (hh : h ∈ Ioo (1/1000:ℝ) 40) (s : ℝ) :
    H false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  dsimp only [p,w,Graph.X,Graph.t,Graph.Y,graph,d1]
  ring

def integral (h : ℝ) := ∫ s in 0..2*Real.pi, H false s h

/-- This identity holds on the open domain of the radial inverse. -/
theorem integral_eq_test (hh : h ∈ Ioo (1/1000:ℝ) 40) : integral h = test h := by
  unfold integral test
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).period ⟨lt_trans (by norm_num) hh.1,hh.2⟩

private theorem valid (hh : h ∈ Ioo (2/1000:ℝ) 37) : h ∈ Ioo (1/1000:ℝ) 40 :=
  ⟨lt_trans (by norm_num) hh.1,lt_trans hh.2 (by norm_num)⟩

theorem period (hh : h ∈ Ioo (2/1000:ℝ) 37) :
    (∫ s in 0..2*Real.pi, H false s h) = Dyadic.ChordForm.chord (a * Real.sqrt h) :=
  integral_eq_test (valid hh)

theorem slope (hh : h ∈ Ioo (2/1000:ℝ) 37) : deriv integral h = deriv test h := by
  have he : integral =ᶠ[𝓝 h] test :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (valid hh)) (fun _ hx => integral_eq_test hx)
  exact he.deriv_eq

/-- A comparison of the normalized displacement and its derivative
    with the nominal angular integral suffices on the launch domain. -/
theorem seven {D : ℝ → ℝ} (hd : ∀ h ∈ Ioo (2/1000:ℝ) 37, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |D h - integral h| ≤ 1/10^400)
    (h₁ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |deriv D h - deriv integral h| ≤ 1/10^400) :
    ∃ q : Fin 7 → ℝ, Function.Injective q ∧ ∀ j,
      q j ∈ Ioo (2/1000:ℝ) 37 ∧ D (q j) = 0 ∧ deriv D (q j) ≠ 0 := by
  refine stable_seven hd ?_ ?_
  · intro h hh
    rw [← integral_eq_test (valid hh)]
    exact h₀ h hh
  · intro h hh
    rw [← slope hh]
    exact h₁ h hh

#print axioms period
#print axioms seven
end Cap75.Nominal

