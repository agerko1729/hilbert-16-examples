import Quartic75.Medium.MCData

/-! # First derivative of the wall height and the turning point -/
namespace MidChord
open Quartic75 Dyadic Set
noncomputable section
set_option autoImplicit false
variable {x : ℝ}

theorem f_der (hx : x ∈ domain) : HasDerivAt f (df x) x := by
  obtain ⟨hq,hk⟩ := ChordForm.admissible (x := x)
    (by linarith only [hx.1]) (by linarith only [hx.2])
  have h : HasDerivAt K (2*(Contact.b-Contact.a*x)) x := by
    apply (ChordForm.K_deriv (ChordForm.wallU_deriv x) (ChordForm.wallW_deriv x)).congr_deriv
    unfold Aux.dK ChordForm.wallU ChordForm.wallW Aux.U Aux.W Contact.b Contact.a
    ring
  apply (((ChordForm.wall_Q_deriv x).log hq.ne').add ((h.log hk.ne').div_const Chart.m)).congr_deriv
  unfold df
  rw [div_div, mul_comm (K x)]

namespace Wall
local notation "ξ" => Contact.xi

theorem turning : ξ ∈ Ioo (453/100000:ℝ) (454/100000) := by
  have hl : 453*S < 100000*xiBox.lo := by decide +kernel
  have hu : 100000*xiBox.hi < 454*S := by decide +kernel
  have hl' : (453:ℝ)*S < 100000*xiBox.lo := by exact_mod_cast hl
  have hu' : (100000:ℝ)*xiBox.hi < 454*S := by exact_mod_cast hu
  have h := Contact.xi_within
  constructor
  · apply lt_of_mul_lt_mul_left _ S_pos.le
    linarith only [h.1,hl']
  · apply lt_of_mul_lt_mul_left _ S_pos.le
    linarith only [h.2,hu']

theorem xi_mem : ξ ∈ domain :=
  ⟨by linarith only [turning.1],by linarith only [turning.2]⟩

theorem stationary : df ξ = 0 := by
  have h := Contact.xi_stationary
  unfold Contact.R at h
  unfold df Q K
  field_simp [Contact.xi_Q.ne', Contact.xi_K.ne', Chart.m_pos.ne']
  linear_combination 2*h

theorem a_bound : Contact.a ≤ 3 := by
  obtain ⟨hc,hc',he,he'⟩ := Chart.rotation_bounds
  have hc₀ : (0:ℝ) ≤ Data.c := by linarith
  have he₀ : (0:ℝ) ≤ Data.e := by linarith
  have hp := Chart.p_bounds.2
  have hq := Chart.q_bounds.2
  unfold Contact.a
  calc
    _ ≤ (11:ℝ)/10*(94/100)^2 + 1254/100*(37/100)^2 := by gcongr
    _ ≤ 3 := by norm_num

theorem b_bound : 8/10 ≤ Contact.b ∧ Contact.b ≤ 11/10 := by
  obtain ⟨hc,hc',he,he'⟩ := Chart.rotation_bounds
  obtain ⟨hd,hd'⟩ := Chart.d_bounds
  have hc₀ : (0:ℝ) ≤ Data.c := by linarith
  have he₀ : (0:ℝ) ≤ Data.e := by linarith
  have hd₀ : (0:ℝ) ≤ Data.d := by linarith
  have hv : 11 ≤ (Data.q:ℝ) - Data.p := by linarith only [Chart.q_bounds.1,Chart.p_bounds.2]
  have hw : (Data.q:ℝ) - Data.p ≤ 12 := by linarith only [Chart.q_bounds.2,Chart.p_bounds.1]
  have hv₀ : 0 ≤ (Data.q:ℝ) - Data.p := by linarith
  unfold Contact.b
  constructor
  · calc
      _ ≤ (11:ℝ)*(93/100)*(36/100)*(25/100) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (12:ℝ)*(94/100)*(37/100)*(258/1000) := by gcongr
      _ ≤ _ := by norm_num

end Wall
end
end MidChord
