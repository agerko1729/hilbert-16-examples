import Quartic75.Exterior.ARPointBound
import Quartic75.Exterior.ARMassBase

/-! # Both scaled outer moments on all three annular intervals -/
namespace RingChord.Outer
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {F : ℝ}
theorem u_mass (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 3/1000) :
    0 ≤ axisMass false (scaled t) true F ∧ axisMass false (scaled t) true F ≤ 2/100 := by
  let L := X true (x false false F)
  let R := X true (x false true F)
  have bounds : -81/100 ≤ L ∧ L ≤ -80/100 ∧ 99/100 ≤ R ∧ R ≤ 994/1000 := outer_u hf ht
  obtain ⟨hl,hl',hr,hr'⟩ := bounds
  have h1 : L ≤ 9/10 := by linarith only [hl']
  have h2 : 9/10 ≤ R := by linarith only [hr]
  have h₀ := Estimates.scaled_cont hf t true
  have hc : ContinuousOn (scaled t true F) (Icc L (9/10)) := h₀.mono (Icc_subset_Icc_right h2)
  have hd : ContinuousOn (scaled t true F) (Icc (9/10) R) := h₀.mono (Icc_subset_Icc_left h1)
  have he := Estimates.enclosure (lo:=0) (hi:=5/1000) hc h1 (by
    intro s hs
    have hh : |s| ≤ 9/10 := abs_le.mpr ⟨by linarith only [hs.1,hl],hs.2⟩
    have hp := u t hf ht ⟨hs.1,hs.2.trans h2⟩ (hh.trans (by norm_num))
    exact ⟨hp.1,hp.2.2 hh⟩)
  have hg := Estimates.enclosure (lo:=0) (hi:=8/100) hd h2 (by
    intro s hs
    have hh : |s| ≤ 994/1000 := abs_le.mpr ⟨by linarith only [hs.1],hs.2.trans hr'⟩
    have hp := u t hf ht ⟨h1.trans hs.1,hs.2⟩ hh
    exact ⟨hp.1,hp.2.1⟩)
  have heq : (∫ s in L..(9/10:ℝ), scaled t true F s) + (∫ s in (9/10:ℝ)..R, scaled t true F s) =
      axisMass false (scaled t) true F :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable_of_Icc h1) (hd.intervalIntegrable_of_Icc h2)
  constructor <;> linarith only [hl,hr',he.1,he.2,hg.1,hg.2,heq]

private theorem compare {l h : ℝ} (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 3/1000)
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hc : ∀ s ∈ interval false false F, |s| ≤ 1 →
      l*base s ≤ scaled t false F s ∧ scaled t false F s ≤ h*base s) :
    l*(486/100) ≤ axisMass false (scaled t) false F ∧ axisMass false (scaled t) false F ≤ h*(492/100) := by
  have ho := (interval_order false false hf).le
  obtain ⟨e₀,e₁,e₂,e₃⟩ := outer_w hf ht
  have hd := integral e₀ e₁ e₂ e₃
  have hu (s : ℝ) (hs : s ∈ interval false false F) : |s| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hs.1,e₀],by linarith only [hs.2,e₃]⟩
  have hi := (Estimates.scaled_cont hf t false).intervalIntegrable_of_Icc (μ:=volume) ho
  have hb (z : ℝ) := (base_cont.const_mul z).intervalIntegrable (μ:=volume) (X false (x false false F)) (X false (x false true F))
  have h₁ := intervalIntegral.integral_mono_on ho (hb l) hi (fun s hs => (hc s hs (hu s hs)).1)
  have h₂ := intervalIntegral.integral_mono_on ho hi (hb h) (fun s hs => (hc s hs (hu s hs)).2)
  rw [intervalIntegral.integral_const_mul] at h₁ h₂
  exact ⟨(mul_le_mul_of_nonneg_left hd.1 hl).trans h₁,h₂.trans (mul_le_mul_of_nonneg_left hd.2 hh)⟩

theorem large (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 3/1000) :
    -31/10 ≤ mass false (scaled t) F ∧ mass false (scaled t) F ≤ -15/10 := by
  have h : Real.exp F ≤ 3/1000 := ht
  have h₁ := u_mass t hf h
  have h₂ := compare t hf h (by norm_num) (by norm_num) (fun s hs ho => w t hf ht hs ho)
  unfold mass
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem small (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 1/10^5) :
    -246/100 ≤ mass false (scaled t) F ∧ mass false (scaled t) F ≤ -230/100 := by
  have h : Real.exp F ≤ 3/1000 := ht.trans (by norm_num)
  have h₁ := u_mass t hf h
  have h₂ := compare t hf h (by norm_num) (by norm_num) (fun s hs ho => w_small t hf ht hs ho)
  unfold mass
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms small
end
end RingChord.Outer
