import Quartic75.Medium.MCIntegrandChain

/-! # Derivative bounds on the coordinates, conics and radicals -/
namespace MidChord.Dens
noncomputable section
open Quartic75 Function
set_option autoImplicit false

abbrev lift (f : ℝ → ℝ) (i : Bool) (p : Pt) : ℝ := f (atc i p)

theorem where_at (i : Bool) {p : Pt} (h : Valid p) : atc i p ∈ domain := by
  cases i
  · exact right_sub h.2
  · exact h.1

theorem coord (i : Bool) : Two (atc i) 1 1 0 := by
  constructor
  · intro p hp
    have h := where_at i hp
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  · intro j
    cases i <;> cases j
    · exact ⟨_,One.const (by norm_num : |(1:ℝ)| ≤ 1),fun _ _ => hasDerivAt_id' _⟩
    · exact ⟨_,One.const (by norm_num : |(0:ℝ)| ≤ 1),fun _ _ => hasDerivAt_const _ _⟩
    · exact ⟨_,One.const (by norm_num : |(0:ℝ)| ≤ 1),fun _ _ => hasDerivAt_const _ _⟩
    · exact ⟨_,One.const (by norm_num : |(1:ℝ)| ≤ 1),fun _ _ => hasDerivAt_id' _⟩

theorem lift_one : Two (fun _ => 1) 1 0 0 := Two.const (by norm_num)

theorem size_of_bounds {f : FN} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ p, Valid p → l ≤ f p ∧ f p ≤ 1) : Size f 1 := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p hp
  rw [abs_of_nonneg (hl.trans h₁)]
  exact h₂

theorem c_size : |(Data.c:ℝ)| ≤ 1 := by exact_mod_cast Data.c_size
theorem e_size : |(Data.e:ℝ)| ≤ 1 := by exact_mod_cast Data.e_size
theorem d_size : |(Data.d:ℝ)| ≤ 1 := by exact_mod_cast Data.d_size
theorem p_size : |(Data.p:ℝ)| ≤ 13 := by exact_mod_cast Data.p_size
theorem q_size : |(Data.q:ℝ)| ≤ 13 := by exact_mod_cast Data.q_size
theorem m_size : |Chart.m| ≤ 1000 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
theorem inv_size {z : ℝ} (hz : 1 ≤ z) : |z⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hz))]
  exact inv_le_one_of_one_le₀ hz

theorem m_inv : |Chart.m⁻¹| ≤ 1 := inv_size (by linarith only [Chart.m_bounds.1])
theorem d_inv : |Dyadic.ChordForm.delta⁻¹| ≤ 1 := inv_size (by linarith only [delta_range.1])

theorem Two.div_const {f : FN} {a b c d z : ℝ} (h : Two f a b c) (hz : |z⁻¹| ≤ d) :
    Two (fun p => f p/z) (d*a) (d*b) (d*c) := by
  simpa only [div_eq_inv_mul] using h.scale hz

theorem wallU (i : Bool) : Two (lift Dyadic.ChordForm.wallU i) 1 1 0 := by
  have h := ((coord i).scale c_size).sub ((Two.const d_size).neg.scale e_size)
  have hv : Size (lift Dyadic.ChordForm.wallU i) 1 := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := wallU_range (where_at i hp)
    rw [abs_le]
    unfold lift
    constructor <;> linarith only [h₁,h₂]
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem wallW (i : Bool) : Two (lift Dyadic.ChordForm.wallW i) 1 1 0 := by
  have h := ((coord i).scale e_size).add ((Two.const d_size).neg.scale c_size)
  have hv : Size (lift Dyadic.ChordForm.wallW i) 1 := by
    intro p hp
    have hq := Q_pos (where_at i hp)
    change 0 < 1 - (lift Dyadic.ChordForm.wallU i p)^2 - (lift Dyadic.ChordForm.wallW i p)^2 at hq
    rw [abs_le]
    constructor <;> nlinarith only [hq,sq_nonneg (lift Dyadic.ChordForm.wallU i p)]
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem q_low (i : Bool) : Low (lift Q i) 10 := fun _ hp => (Q_bounds (where_at i hp)).1
theorem k_low (i : Bool) : Low (lift K i) 10 := fun _ hp => (K_bounds (where_at i hp)).1
theorem klow : Low (uncurry k) 10 := fun _ hp => (k_bounds hp.1 hp.2).1

theorem qjet (i : Bool) : Two (lift Q i) 1 4 4 := by
  have h := (lift_one.sub (wallU i).sq).sub (wallW i).sq
  have hv : Size (lift Q i) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10)
    fun _ hp => Q_bounds (where_at i hp)
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem wallK (i : Bool) : Two (lift K i) 1 52 52 := by
  have h := (lift_one.sub ((wallU i).sq.scale p_size)).sub ((wallW i).sq.scale q_size)
  have hv : Size (lift K i) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10)
    fun _ hp => K_bounds (where_at i hp)
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem kjet : Two (uncurry k) 1 (10^6) (10^12) := by
  have hq (i : Bool) := (qjet i).log (q_low i) (qjet i).val
  have hk := (wallK false).log (k_low false) (wallK false).val
  have h := (((hq false).add (hk.div_const m_inv)).sub (hq true)).scale m_size
  have hv : Size (uncurry k) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10)
    fun _ hp => k_bounds hp.1 hp.2
  exact (h.exp hv).mono le_rfl (by norm_num) (by norm_num)

theorem ujet : Two (uncurry u) 1 (10^9) (10^19) := by
  have h := (((((lift_one.sub (qjet true)).scale q_size).sub lift_one).add kjet).div_const d_inv)
  have hl : Low (uncurry U) 10000 := fun _ hp => (U_range hp.1 hp.2).1
  have hv : Size (uncurry U) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10000)
    fun _ hp => U_range hp.1 hp.2
  exact (h.sqrt hl hv).mono le_rfl (by norm_num) (by norm_num)

theorem wjet : Two (uncurry w) 1 (10^9) (10^19) := by
  have h := ((lift_one.sub ((lift_one.sub (qjet true)).scale p_size)).sub kjet).div_const d_inv
  have hl : Low (uncurry W) 10000 := fun _ hp => (W_range hp.1 hp.2).1
  have hv : Size (uncurry W) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10000)
    fun _ hp => W_range hp.1 hp.2
  exact (h.sqrt hl hv).neg.mono le_rfl (by norm_num) (by norm_num)

end
end MidChord.Dens
