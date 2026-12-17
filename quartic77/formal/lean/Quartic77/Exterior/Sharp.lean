import Quartic77.ConcreteBounds

/-! # Sharp geometry bounds for the peak and annular charts -/
namespace Peak77
noncomputable section
open Quartic77
set_option autoImplicit false

abbrev p : ℝ := Concrete.raw.p

set_option maxRecDepth 65536 in
theorem p_sharp : 1013216801589/10^12 ≤ p ∧ p ≤ 1013216801590/10^12 := by
  have hl : 1013216801589/10^12 ≤ Concrete.raw.p := by decide +kernel
  have hu : Concrete.raw.p ≤ 1013216801590/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem p_bounds : 1013/1000 < p ∧ p < 1014/1000 := by
  constructor <;> linarith only [p_sharp.1,p_sharp.2]

abbrev q : ℝ := Concrete.raw.q

set_option maxRecDepth 65536 in
theorem q_sharp : 10491530294528/10^12 ≤ q ∧ q ≤ 10491530294529/10^12 := by
  have hl : 10491530294528/10^12 ≤ Concrete.raw.q := by decide +kernel
  have hu : Concrete.raw.q ≤ 10491530294529/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem q_bounds : 10491/1000 < q ∧ q < 10492/1000 := by
  constructor <;> linarith only [q_sharp.1,q_sharp.2]

abbrev d : ℝ := Concrete.raw.d

set_option maxRecDepth 65536 in
theorem d_sharp : 283411314741/10^12 ≤ d ∧ d ≤ 283411314742/10^12 := by
  have hl : 283411314741/10^12 ≤ Concrete.raw.d := by decide +kernel
  have hu : Concrete.raw.d ≤ 283411314742/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem d_bounds : 283/1000 < d ∧ d < 284/1000 := by
  constructor <;> linarith only [d_sharp.1,d_sharp.2]

abbrev c : ℝ := Concrete.raw.c

set_option maxRecDepth 65536 in
theorem c_sharp : 936313505357/10^12 ≤ c ∧ c ≤ 936313505358/10^12 := by
  have hl : 936313505357/10^12 ≤ Concrete.raw.c := by decide +kernel
  have hu : Concrete.raw.c ≤ 936313505358/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem c_bounds : 936/1000 < c ∧ c < 937/1000 := by
  constructor <;> linarith only [c_sharp.1,c_sharp.2]

abbrev e : ℝ := Concrete.raw.e

set_option maxRecDepth 65536 in
theorem e_sharp : 351165231316/10^12 ≤ e ∧ e ≤ 351165231317/10^12 := by
  have hl : 351165231316/10^12 ≤ Concrete.raw.e := by decide +kernel
  have hu : Concrete.raw.e ≤ 351165231317/10^12 := by decide +kernel
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem e_bounds : 351/1000 < e ∧ e < 352/1000 := by
  constructor <;> linarith only [e_sharp.1,e_sharp.2]

end
end Peak77
