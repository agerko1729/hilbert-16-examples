import Quartic75.Flow.LMNominalSigns
import Quartic75.Flow.UMNominalGraph
import Quartic75.Flow.UMEnergyData
import Quartic75.Flow.UMPrimitive
import Quartic75.Flow.UMTheta

/-!
# The nominal angular integral above the wall

Here the wall segment travels from right to left. On the rest of
the curve the integrand has a common primitive on the whole level.
Hence the negative period again gives the short-chord integral.
-/

noncomputable section
namespace Cap75.Upper.Nominal
open Set Filter Quartic75
open scoped Topology
set_option autoImplicit false

local notation "π" => Real.pi
variable {h : ℝ}

/-- At angle π a radius 0.63 + u with u positive traces exactly the
    cut maximum and gives deficit u³. -/
private theorem mid_hit (hh : h ∈ Ioo (1/1000:ℝ) 40) :
    ∃ r ∈ Icc (1/100:ℝ) 6, 63/100 < r ∧ A false π r = h := by
  have hf : Continuous (fun u : ℝ => u^3) := by fun_prop
  have hmem : h ∈ Icc ((0:ℝ)^3) (5^3) := by
    constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 5) hf.continuousOn hmem
  have hpos : 0 < z := by
    rcases hz.1.eq_or_lt with e|e
    · rw [← e] at he
      linarith only [he,hh.1]
    · exact e
  have hF := (Geom.unclip tile_zero).2.2
  simp only [point,add_zero] at hF
  change F false 0 0 = Dyadic.Contact.height xi at hF
  have hB : B false 0 0 = 0 := by rw [B,hF,xi,Dyadic.Contact.xi_height,sub_self,zero_div]
  have hY : 63/100 + (63/100 + z) * Real.cos π = -z := by rw [Real.cos_pi]; ring
  have ht : stretch false (-z) = 0 := by
    rw [stretch_nominal,max_eq_right (neg_nonpos.mpr hpos.le)]
    norm_num
  refine ⟨63/100 + z,⟨by linarith only [hpos],by linarith only [hz.2]⟩,by linarith only [hpos],?_⟩
  simp only [A,Real.sin_pi,mul_zero,hY,ht,hB,et,Bool.false_eq_true,if_false,zero_mul,add_zero]
  linarith only [he]

private def graph (hh : h ∈ Ioo (1/1000:ℝ) 40) : Graph h where
  r := fun s => R false s h
  smooth s := (R_smooth (b := false) (s := s) hh).comp
    (f := fun z : ℝ => (z,h)) s (contDiffAt_id.prodMk contDiffAt_const)
  positive s := lt_trans (by norm_num) (R_mem (b := false) (s := s) hh).1
  closed := by simpa only [zero_add] using R_period (b := false) (s := 0) hh
  mid := by
    obtain ⟨r,hr,ht,he⟩ := mid_hit hh
    change 63/100 + R false π h * Real.cos π < 0
    rw [R_unique hh hr he,Real.cos_pi]
    linarith only [ht]
  pos s := by
    have hu := Geom.unclip (R_tile (b := false) (s := s) hh)
    exact ⟨hu.1,hu.2.1⟩
  level s := by
    have hf := (Geom.unclip (R_tile (b := false) (s := s) hh)).2.2
    have he := A_R (b := false) (s := s) hh
    simp only [A,B,et,Bool.false_eq_true,if_false,zero_mul,add_zero,hf] at he
    exact he

theorem Graph.period (d : Graph h) (hh : h ∈ Ioo 0 40) :
    (∫ s in 0..2*π, -d.curve.pull s) = Dyadic.ChordForm.chord (a * Real.sqrt h) := by
  have hs : Real.sqrt h ≤ 7 := by nlinarith only [Real.sq_sqrt hh.1.le,hh.2]
  have hv : 0 < a * Real.sqrt h := mul_pos a_pos (Real.sqrt_pos.mpr hh.1)
  have hv' : a * Real.sqrt h ≤ 3/1000 :=
    (mul_le_mul a_bounds.2.le hs (Real.sqrt_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨_,_,hc⟩ := Dyadic.ChordForm.contacts_exist hv hv'
  obtain ⟨i,j,hi,hij,hj,c,h₁,h₂,h₃⟩ := d.partition hh.1.le hc
  exact d.curve.full_integral hi hij hj hv hv' c d.ends.1 d.ends.2 h₁ h₂ h₃

private theorem H_curve (hh : h ∈ Ioo (1/1000:ℝ) 40) (s : ℝ) :
    H false s h = -(graph hh).curve.pull s := by
  rw [H_false hh s,(graph hh).pull_eq]
  dsimp only [Upper.p,Upper.w,X,Y,t,graph,d1]
  ring

def integral (h : ℝ) := ∫ s in 0..2*π, H false s h

theorem integral_eq_test (hh : h ∈ Ioo (1/1000:ℝ) 40) : integral h = Cap75.Nominal.test h := by
  unfold integral Cap75.Nominal.test
  rw [intervalIntegral.integral_congr (fun s _ => H_curve hh s)]
  exact (graph hh).period ⟨lt_trans (by norm_num) hh.1,hh.2⟩

private theorem valid (hh : h ∈ Ioo (2/1000:ℝ) 37) : h ∈ Ioo (1/1000:ℝ) 40 :=
  ⟨lt_trans (by norm_num) hh.1,lt_trans hh.2 (by norm_num)⟩

theorem period (hh : h ∈ Ioo (2/1000:ℝ) 37) :
    (∫ s in 0..2*π, H false s h) = Dyadic.ChordForm.chord (a * Real.sqrt h) :=
  integral_eq_test (valid hh)

theorem slope (hh : h ∈ Ioo (2/1000:ℝ) 37) : deriv integral h = deriv Cap75.Nominal.test h := by
  have he : integral =ᶠ[𝓝 h] Cap75.Nominal.test :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds (valid hh)) (fun _ hx => integral_eq_test hx)
  exact he.deriv_eq

theorem seven {D : ℝ → ℝ} (hd : ∀ h ∈ Ioo (2/1000:ℝ) 37, DifferentiableAt ℝ D h)
    (h₀ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |D h - integral h| ≤ 1/10^400)
    (h₁ : ∀ h ∈ Ioo (2/1000:ℝ) 37, |deriv D h - deriv integral h| ≤ 1/10^400) :
    ∃ q : Fin 7 → ℝ, Function.Injective q ∧ ∀ j,
      q j ∈ Ioo (2/1000:ℝ) 37 ∧ D (q j) = 0 ∧ deriv D (q j) ≠ 0 := by
  refine Cap75.Nominal.stable_seven hd ?_ ?_
  · intro h hh
    rw [← integral_eq_test (valid hh)]
    exact h₀ h hh
  · intro h hh
    rw [← slope hh]
    exact h₁ h hh

#print axioms period
#print axioms seven
end Cap75.Upper.Nominal

