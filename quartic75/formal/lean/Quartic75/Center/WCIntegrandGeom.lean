import Quartic75.Center.WCIntegrandBase
import Quartic75.Center.WCIntegrandJet

/-! # Bounds for both coordinates through two derivatives -/
namespace WideChord.Dens
noncomputable section
open Quartic75 Function
set_option autoImplicit false
export MidChord.Dens (c_size e_size d_size p_size q_size m_size d_inv m_inv
  a0_size a1_size a2_size a3_size a4_size a5_size g_size neg2)

def S (isArc : Bool) : Set Pt := {p | p.1 ∈ span ∧ p.2 ∈ if isArc then right else domain}

theorem sopen (i : Bool) : IsOpen (S i) := by
  cases i <;> exact (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)

variable {v : Bool}

theorem where_at {p : Pt} (h : p ∈ S v) : atc false p ∈ domain := by
  cases v
  · exact h.2
  · exact right_sub h.2

theorem coord (i : Bool) : Two (S v) (atc i) 1 1 0 := by
  constructor
  · intro p hp
    rw [abs_le]
    cases i
    · have h := where_at hp
      constructor <;> linarith only [h.1,h.2]
    · change -1 ≤ p.1 ∧ p.1 ≤ 1
      constructor <;> linarith only [hp.1.1,hp.1.2]
  · intro j
    cases i <;> cases j
    · exact ⟨_,One.const (by norm_num : |(1:ℝ)| ≤ 1),fun _ _ => hasDerivAt_id' _⟩
    · exact ⟨_,One.const (by norm_num : |(0:ℝ)| ≤ 1),fun _ _ => hasDerivAt_const _ _⟩
    · exact ⟨_,One.const (by norm_num : |(0:ℝ)| ≤ 1),fun _ _ => hasDerivAt_const _ _⟩
    · exact ⟨_,One.const (by norm_num : |(1:ℝ)| ≤ 1),fun _ _ => hasDerivAt_id' _⟩

theorem lift_one : Two (S v) (fun _ => 1) 1 0 0 := Two.const (by norm_num)

theorem size_of_bounds {f : FN} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ p, p ∈ S v → l ≤ f p ∧ f p ≤ 1) : Size (S v) f 1 := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p hp
  rw [abs_of_nonneg (hl.trans h₁)]
  exact h₂

theorem Two.div_const {f : FN} {a b c d z : ℝ} (h : Two (S v) f a b c) (hz : |z⁻¹| ≤ d) :
    Two (S v) (fun p => f p/z) (d*a) (d*b) (d*c) := by
  simpa only [div_eq_inv_mul] using h.scale hz

theorem wallU (v : Bool) : Two (S v) (lift Dyadic.ChordForm.wallU false) 1 1 0 := by
  have h := ((coord (v:=v) false).scale c_size).sub ((Two.const d_size).neg.scale e_size)
  have hv : Size (S v) (lift Dyadic.ChordForm.wallU false) 1 := by
    intro p hp
    have hq := Q_pos (where_at hp)
    change 0 < 1 - (lift Dyadic.ChordForm.wallU false p)^2 - (lift Dyadic.ChordForm.wallW false p)^2 at hq
    rw [abs_le]
    constructor <;> nlinarith only [hq,sq_nonneg (lift Dyadic.ChordForm.wallW false p)]
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem wallW (v : Bool) : Two (S v) (lift Dyadic.ChordForm.wallW false) 1 1 0 := by
  have h := ((coord (v:=v) false).scale e_size).add ((Two.const d_size).neg.scale c_size)
  have hv : Size (S v) (lift Dyadic.ChordForm.wallW false) 1 := by
    intro p hp
    have hq := Q_pos (where_at hp)
    change 0 < 1 - (lift Dyadic.ChordForm.wallU false p)^2 - (lift Dyadic.ChordForm.wallW false p)^2 at hq
    rw [abs_le]
    constructor <;> nlinarith only [hq,sq_nonneg (lift Dyadic.ChordForm.wallU false p)]
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem q_low (v : Bool) : Low (S v) (lift Q false) 100 := fun _ hp => (Q_bounds (where_at hp)).1
theorem k_low (v : Bool) : Low (S v) (lift K false) 100 := fun _ hp => (K_bounds (where_at hp)).1
theorem klow : Low (S true) (uncurry k) 100 :=
  fun _ hp => le_trans (by norm_num) (k_bounds hp.1 hp.2).1

theorem qjet (v : Bool) : Two (S v) (lift Q false) 1 4 4 := by
  have h := (lift_one.sub (wallU v).sq).sub (wallW v).sq
  have hv : Size (S v) (lift Q false) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/100)
    fun _ hp => Q_bounds (where_at hp)
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem wallK (v : Bool) : Two (S v) (lift K false) 1 52 52 := by
  have h := (lift_one.sub ((wallU v).sq.scale p_size)).sub ((wallW v).sq.scale q_size)
  have hv : Size (S v) (lift K false) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/100)
    fun _ hp => K_bounds (where_at hp)
  exact (h.resize hv).mono le_rfl (by norm_num) (by norm_num)

theorem zjet : Two (S true) (atc true) 1 1 0 := coord true
theorem zlow : Low (S true) (atc true) 100 :=
  fun _ hp => le_trans (by norm_num) hp.1.1.le

theorem kjet : Two (S true) (uncurry k) 1 (10^7) (10^14) := by
  have hq := (qjet true).log (q_low true) (qjet true).val
  have hk := (wallK true).log (k_low true) (wallK true).val
  have h := ((hq.add (hk.div_const m_inv)).sub (zjet.log zlow zjet.val)).scale m_size
  have hv : Size (S true) (uncurry k) 1 := fun p hp => by
    change |k p.1 p.2| ≤ 1
    obtain ⟨h₁,h₂⟩ := k_bounds hp.1 hp.2
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  exact (h.exp hv).mono le_rfl (by norm_num) (by norm_num)

theorem ujet : Two (S true) (uncurry u) 1 (10^10) (10^21) := by
  have h := (((((lift_one.sub zjet).scale q_size).sub lift_one).add kjet).div_const d_inv)
  have hl : Low (S true) (uncurry U) 10000 := fun _ hp => (U_range hp.1 hp.2).1
  have hv : Size (S true) (uncurry U) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10000)
    fun _ hp => U_range hp.1 hp.2
  exact (h.sqrt hl hv).mono le_rfl (by norm_num) (by norm_num)

theorem wjet : Two (S true) (uncurry w) 1 (10^10) (10^21) := by
  have h := ((lift_one.sub ((lift_one.sub zjet).scale p_size)).sub kjet).div_const d_inv
  have hl : Low (S true) (uncurry W) 10000 := fun _ hp => (W_range hp.1 hp.2).1
  have hv : Size (S true) (uncurry W) 1 := size_of_bounds (by norm_num : (0:ℝ) ≤ 1/10000)
    fun _ hp => W_range hp.1 hp.2
  exact (h.sqrt hl hv).neg.mono le_rfl (by norm_num) (by norm_num)

end
end WideChord.Dens
