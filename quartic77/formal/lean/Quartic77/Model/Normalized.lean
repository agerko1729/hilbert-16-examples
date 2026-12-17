import Quartic77.Model.Sizes
import Quartic77.Model.Zero

/-! # Comparison with the scaled model, including at zero deficit -/
namespace Quartic77.Chord
open Center77.Nominal Set
noncomputable section

def scaled (i : Bool) (z : ℝ) := factor i * test0 (energy i z)

theorem scaled_zero (i : Bool) : scaled i 0 = 0 := by simp [scaled,energy,at_zero]

theorem scaled_cont_zero (i : Bool) : ContinuousAt (scaled i) 0 := by
  have hz : ContinuousAt test0 (energy i 0) := by simpa [energy] using continuous_zero
  exact continuousAt_const.mul (hz.comp (energy_deriv i 0).continuousAt)

theorem scaled_deriv {i : Bool} {z : ℝ} (h : energy i z ∈ band i) :
    HasDerivAt (scaled i) (2*z*gain i*deriv test (energy i z)) z := by
  apply (((deriv_pos h).comp z (energy_deriv i z)).const_mul (factor i)).congr_deriv
  unfold gain; ring

namespace Size
variable (m : Size) {z x t : ℝ}

theorem in_band (hz : z ∈ Ioc 0 m.H) : energy m.short z ∈ band m.short := by
  have hs := speed_pos m.short
  have hp := mul_pos hs hz.1
  have hv := (mul_le_mul_of_nonneg_left hz.2 hs.le).trans_lt m.bounds.2.2.1
  exact ⟨sq_pos_of_pos hp,pow_lt_pow_left₀ hv hp.le (by decide)⟩

theorem shift (ht : |t| ≤ m.H/m.X)
    (hx : |x-ξ-m.stretch*t| ≤ (rad m.short)^2) :
    |gain m.short*P x wall - m.wallTab.val t| ≤ (m.price:ℝ)*m.delta := by
  let v := (x-ξ)/m.stretch
  have ha := m.stretch_pos
  have hp : m.stretch*v = x-ξ := by unfold v;field_simp
  have he : |v-t| ≤ m.delta := by
    apply le_of_mul_le_mul_right _ ha
    rw [←abs_of_pos ha,←abs_mul]
    rw [show (v-t)*m.stretch = x-ξ-m.stretch*t by rw [sub_mul,mul_comm v,hp,mul_comm t],
      abs_of_pos ha]
    exact hx.trans m.stretch_error
  have hv : |v| ≤ 1 := by
    linarith only [abs_sub_abs_le_abs_sub v t,he,ht,m.bounds.2.2.2.2]
  have ht' : |t| ≤ 1 := by linarith only [ht,m.bounds.2.2.2.1,m.bounds.2.2.2.2]
  have h := m.wall_diff hv ht'
  rw [wall_val,mul_assoc,hp] at h
  change |(wallRow m.short).val (u x) - m.wallTab.val t| ≤ _ at h
  rw [wallRow_val] at h
  exact h.trans (mul_le_mul_of_nonneg_left he m.price_pos.le)

theorem pair_error (hz : z ∈ Ioc 0 m.H) :
    |gain m.short*deriv test (energy m.short z) + 2*m.wallTab.val (z/m.X)| ≤
      2*(gain m.short*rad m.short*err m.short + m.price*m.delta) := by
  let h := energy m.short z
  have he : h ∈ band m.short := m.in_band hz
  have ht := mul_pos (speed_pos m.short) hz.1
  obtain ⟨hl,hr⟩ := positions ht (endpoints he)
  change |L h-ξ+κ*(speed m.short*z)| ≤ _ at hl
  change |R h-ξ-κ*(speed m.short*z)| ≤ _ at hr
  have hs : m.stretch*(z/m.X) = κ*(speed m.short*z) := by
    have hn := m.X_pos.ne'
    unfold stretch;field_simp
  have hv : |z/m.X| ≤ m.H/m.X := by
    rw [abs_of_pos (div_pos hz.1 m.X_pos)]
    exact div_le_div_of_nonneg_right hz.2 m.X_pos.le
  have ha := m.shift (t := -(z/m.X)) (x := L h) (by rw [abs_neg];exact hv)
    (by rwa [mul_neg,sub_neg_eq_add,hs])
  have hb := m.shift (x := R h) hv (by rwa [hs])
  rw [m.wall_odd,sub_neg_eq_add] at ha
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (slope_bound he)).1 (gain_pos m.short).le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (slope_bound he)).2 (gain_pos m.short).le
  rw [abs_le] at ha hb ⊢
  change -_ ≤ gain _*deriv test h + _ ∧ gain _*deriv test h + _ ≤ _
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h₁,h₂]

theorem deriv_error (hz : z ∈ Ioc 0 m.H) :
    |deriv (scaled m.short) z - deriv (shape m.short) z| ≤ m.epsilon := by
  let i := m.short
  let B := gain i*rad i*err i + (m.price:ℝ)*m.delta
  have bp : 0 ≤ B := add_nonneg
    (mul_nonneg (mul_nonneg (gain_pos _).le (rad_pos _).le) (err_pos _).le)
    (mul_nonneg m.price_pos.le m.bounds.2.2.2.1.le)
  have hv : |z/m.X| ≤ 1 := by
    rw [abs_of_pos (div_pos hz.1 m.X_pos),div_le_one m.X_pos]
    exact hz.2.trans m.bounds.2.1.le
  have hs : m.X*(z/m.X) = z := by have hx := m.X_pos.ne';field_simp
  have ha := m.goal_error hv
  rw [hs,abs_le] at ha
  have hb : |gain m.short*deriv test (energy m.short z)+2*m.wallTab.val (z/m.X)| ≤ 2*B :=
    m.pair_error hz
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hz.1.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hz.1.le
  have h3 := mul_le_mul_of_nonneg_right hz.2 bp
  have hc : 4*m.H*B+m.fee ≤ m.epsilon := m.errors.1
  rw [(scaled_deriv (m.in_band hz)).deriv,abs_le]
  constructor <;> linarith only [ha.1,ha.2,h1,h2,h3,hc]

theorem value_error (hz : z ∈ Ioc 0 m.H) :
    |scaled m.short z - shape m.short z| ≤ m.tol/2 := by
  let f := fun x => scaled m.short x - shape m.short x
  let g := fun x => deriv (scaled m.short) x - deriv (shape m.short) x
  have hd (x : ℝ) (h : x ∈ Ioc 0 z) : HasDerivAt f (g x) x :=
    ((scaled_deriv (m.in_band ⟨h.1,h.2.trans hz.2⟩)).differentiableAt.hasDerivAt).sub
      (shape_deriv m.short x).differentiableAt.hasDerivAt
  have hc : ContinuousOn f (Icc 0 z) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x
      exact ((scaled_cont_zero m.short).sub (shape_deriv m.short 0).continuousAt).continuousWithinAt
    · exact (hd x ⟨e,hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f g hz.1 hc
    (fun x hx => hd x ⟨hx.1,hx.2.le⟩)
  have hf : f 0 = 0 := by unfold f;rw [scaled_zero,shape_zero,sub_zero]
  rw [hf,sub_zero,sub_zero,eq_div_iff hz.1.ne'] at he
  have h' : |g v| ≤ m.epsilon := m.deriv_error ⟨hv.1,hv.2.le.trans hz.2⟩
  change |f z| ≤ _
  rw [←he,abs_mul,abs_of_pos hz.1]
  exact (mul_le_mul h' hz.2 hz.1.le m.errors.2.1.le).trans m.errors.2.2.2

end Size
end
end Quartic77.Chord
