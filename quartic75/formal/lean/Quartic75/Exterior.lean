import Quartic75.Exterior35
import Quartic75.Chord
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Fifty-nine marked zeros on the exterior sections

The 35 low and late intervals end before j = 3. The 24 chord intervals
start after j = 3 on the central sections. The signed-height integral
and normalized actual displacement use the same functions I and D in
all three ranges. The upper central limiting test supplies the chord
function.
-/

namespace Quartic75.Exterior
open Set
noncomputable section

/-- The allowed marks. T is the tangency energy and t the chord scale. -/
def band (m C T t : ℝ) : Set (Fin 6 × ℝ) := band35 m C ∪ Chord.band T t

/-- Analytic and numerical inputs for the three ranges. -/
structure Estimates (m C T t δ : ℝ) (D I : Fin 6 → ℝ → ℝ) : Prop where
  low : ∀ k, Low.Bounds m δ (I (Low.family k)) (D (Low.family k)) k
  late : Late.Estimates m C δ D I
  chord : ∃ d, Chord.Bounds m C T t δ D (test (I 1) m 1) d

variable {m C T t δ : ℝ} {D I : Fin 6 → ℝ → ℝ}

/-- Every allowed mark has a neighborhood within its section. -/
theorem section_open (h : Estimates m C T t δ D I) (k : Fin 6) :
    IsOpen {x : ℝ | (k,x) ∈ band m C T t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  rcases hx with (hl|hr) | hc
  · obtain ⟨j,hj,he⟩ := hl
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds he)
      (fun _ hy => Or.inl (Or.inl ⟨j,hj,hy⟩))
  · obtain ⟨j,hj,he⟩ := hr
    exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds he)
      (fun _ hy => Or.inl (Or.inr ⟨j,hj,hy⟩))
  · obtain ⟨f,j,v,hv,he⟩ := hc
    obtain ⟨hf,he'⟩ := Prod.mk.inj he
    obtain ⟨d,hb⟩ := h.chord
    obtain ⟨hp,ha,_⟩ := Chord.shape hb.tpos hb.tsmall j
    have hi : x ∈ Ioo (Chord.energy T (Chord.high t j)) (Chord.energy T (Chord.low t j)) :=
      he'.symm ▸ ⟨Chord.energy_decreasing (hp.trans hv.1) hv.2, Chord.energy_decreasing hp hv.1⟩
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi) ?_
    intro y hy
    have cv : ContinuousOn (Chord.energy T) (Icc (Chord.low t j) (Chord.high t j)) :=
      fun v _ => (Chord.energy_deriv T v).continuousAt.continuousWithinAt
    obtain ⟨w,hw,heq⟩ := intermediate_value_Ioo' ha.le cv hy
    exact Or.inr ⟨f,j,w,hw,by rw [hf, heq]⟩

/-- The peak and annular bands on the same marking ray have disjoint
energies. The convenient separator log(1/20) works for the explicit
windows, independently of the exact saddle energy. -/
theorem major (h : Estimates m C T t δ D I) {z : Fin 6 × ℝ}
    (hz : z ∈ band m C T t) (hf : z.1 = 2 ∨ z.1 = 3) :
    Real.log (1/20) < z.2 := by
  rcases hz with (hl|hr) | hc
  · obtain ⟨k,hk,hx⟩ := hl
    have htab : ∀ k : Fin 18, Low.family k = 2 ∨ Low.family k = 3 →
        5*10^23 < Low.lo (Low.row k) := by decide +kernel
    have hlow : (5*10^23 : ℝ) < Low.lo (Low.row k) := by
      exact_mod_cast htab k (hk ▸ hf)
    apply lt_trans _ hx.1
    change Real.log (1/20) < Real.log ((Low.lo (Low.row k) : ℝ) / 10^25)
    exact Real.log_lt_log (by norm_num) (by linarith only [hlow])
  · have hpos : 0 < m := by linarith only [h.late.large]
    apply lt_trans _ (late_after hpos h.late.start hr)
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · obtain ⟨f,_,_,_,he⟩ := hc
    have hc : z.1.val < 2 := by rw [he]; exact f.isLt
    omega

theorem annulus {z : Fin 6 × ℝ} (hz : z ∈ band m C T t)
    (hf : z.1 = 4 ∨ z.1 = 5) : z.2 < Real.log (1/20) := by
  rcases hz with (hl|hr) | hc
  · obtain ⟨k,hk,hx⟩ := hl
    have htab : ∀ k : Fin 18, Low.family k = 4 ∨ Low.family k = 5 →
        Low.hi (Low.row k) < 5*10^23 := by decide +kernel
    have hu : (Low.hi (Low.row k) : ℝ) < 5*10^23 := by
      exact_mod_cast htab k (hk ▸ hf)
    have hp : (0 : ℝ) < Low.hi (Low.row k) := by
      obtain ⟨hp,hlt,_⟩ := Low.row_order (Low.row k)
      exact_mod_cast hp.trans hlt
    apply lt_trans hx.2
    change Real.log ((Low.hi (Low.row k) : ℝ) / 10^25) < Real.log (1/20)
    exact Real.log_lt_log (by positivity) (by linarith only [hu])
  · obtain ⟨k,hk,_⟩ := hr
    have hu : ∀ k : Fin 17, (Late.family k).val < 4 := by decide +kernel
    have he := hu k
    omega
  · obtain ⟨f,_,_,_,he⟩ := hc
    have hc : z.1.val < 2 := by rw [he]; exact f.isLt
    omega

theorem simple_roots (h : Estimates m C T t δ D I) :
    ∃ f : Fin 59 → Fin 6 × ℝ, Function.Injective f ∧ ∀ k,
      f k ∈ band m C T t ∧ D (f k).1 (f k).2 = 0 ∧ deriv (D (f k).1) (f k).2 ≠ 0 := by
  have hm : 0 < m := by linarith only [h.late.large]
  let S := fun z : Fin 6 × ℝ => D z.1 z.2 = 0 ∧ deriv (D z.1) z.2 ≠ 0
  obtain ⟨d,hd⟩ := h.chord
  apply combine (a := 35) (b := 24)
    (P := fun z => z ∈ band35 m C ∧ S z)
    (Q := fun z => z ∈ Chord.band T t ∧ z.1.val < 2 ∧ 3 < m*z.2+C ∧ S z)
    (R := fun z => z ∈ band m C T t ∧ S z)
  · exact simple_roots_35 h.low h.late
  · exact Chord.simple_roots_24 hd
  · intro z hl hr
    exact (before_chords hm h.late.start hl.1).asymm hr.2.2.1
  · exact fun _ h => ⟨Or.inl h.1, h.2⟩
  · exact fun _ h => ⟨Or.inr h.1, h.2.2.2⟩

theorem strict_roots (h : Estimates m C T t δ D I)
    (hd : ∀ z ∈ band m C T t, ContDiffAt ℝ 1 (D z.1) z.2) :
    ∃ f : Fin 59 → Fin 6 × ℝ, Function.Injective f ∧ ∀ k,
      f k ∈ band m C T t ∧ D (f k).1 (f k).2 = 0 ∧ deriv (D (f k).1) (f k).2 ≠ 0 ∧
        HasStrictDerivAt (D (f k).1) (deriv (D (f k).1) (f k).2) (f k).2 := by
  obtain ⟨f,hf,hz⟩ := simple_roots h
  refine ⟨f,hf,?_⟩
  intro k
  obtain ⟨hb,h0,hn⟩ := hz k
  exact ⟨hb,h0,hn,(hd _ hb).hasStrictDerivAt (by simp)⟩

end
end Quartic75.Exterior
