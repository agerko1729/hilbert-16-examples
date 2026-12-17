import Quartic75.Tangency.DYSeries

/-!
# Seven distinct simple zeros of a short-chord test

Given the expansion, each closed bracket has exactly one zero. It
lies in the interior. The derivative has constant strict sign on
the entire bracket. The statement concerns the limiting chord test.
-/

namespace Dyadic.Series
noncomputable section
open Quartic75 Set
open Quartic75.ChordSigns (lower upper)
set_option autoImplicit false

local notation "a" => Cheb.ordinary
variable {G : ℝ → ℝ} {c : ℕ → ℝ}

structure ShortRoot (G : ℝ → ℝ) (j : Fin 7) (v : ℝ) : Prop where
  window : v ∈ Ioo (a * lower j) (a * upper j)
  zero : G v = 0
  simple : deriv G v ≠ 0
  unique : ∀ x ∈ Icc (a * lower j) (a * upper j), G x = 0 → x = v

private theorem scale_pos : 0 < a :=
  lt_trans (by positivity) Cheb.ordinary_bounds.1

private theorem scale_small : a < 3/10^22 :=
  lt_trans Cheb.ordinary_bounds.2 (by norm_num)

theorem Expansion.short_root (h : Expansion G c) (j : Fin 7) :
    ∃ v, ShortRoot G j v := by
  let s : ℝ := ChordSigns.sign (ChordSigns.positive j)
  have hu {u : ℝ} (hu : u ∈ Ioo (1/20:ℝ) 6) : u ∈ Ioo 0 6 :=
    ⟨lt_trans (by positivity) hu.1, hu.2⟩
  obtain ⟨hl,hr,hd⟩ := ChordSigns.small_margins scale_pos scale_small Result.enclosed
    (fun _ hx => (h.bounds (hu hx)).1.le) (fun _ hx => (h.bounds (hu hx)).2.le) j
  obtain ⟨hlo,hab,hhi⟩ := ChordSigns.coordinates j
  have hp : 0 < a * lower j := mul_pos scale_pos (lt_trans (by positivity) hlo)
  have hab' := mul_lt_mul_of_pos_left hab scale_pos
  have hhi' : a * upper j < 6*a := by
    rw [_root_.mul_comm 6]
    exact mul_lt_mul_of_pos_left hhi scale_pos
  have diff (x) (hx : x ∈ Icc (a * lower j) (a * upper j)) : DifferentiableAt ℝ G x :=
    (h.deriv_sum ⟨hp.trans_le hx.1, hx.2.trans_lt hhi'⟩).1
  have hc : ContinuousOn G (Icc (a * lower j) (a * upper j)) :=
    fun x hx => (diff x hx).continuousAt.continuousWithinAt
  have slopes (x) (hx : x ∈ Icc (a * lower j) (a * upper j)) :
      0 < s * deriv G x := by
    have hx' : x/a ∈ Icc (lower j) (upper j) := by
      constructor
      · exact (le_div_iff₀ scale_pos).mpr (by rw [_root_.mul_comm]; exact hx.1)
      · exact (div_le_iff₀ scale_pos).mpr (by rw [_root_.mul_comm]; exact hx.2)
    have h' := hd (x/a) hx'
    rw [mul_div_cancel₀ _ scale_pos.ne'] at h'
    have hxpos := hp.trans_le hx.1
    exact lt_trans (by positivity) ((lt_div_iff₀ (by positivity : 0 < 2*x)).mp h')
  let U := fun x => s * G x
  have hm : StrictMonoOn U (Icc (a * lower j) (a * upper j)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuousOn_const.mul hc)
    intro x hx
    have hx' := interior_subset hx
    change 0 < deriv (fun y => s * G y) x
    rw [((diff x hx').hasDerivAt.const_mul s).deriv]
    exact slopes x hx'
  have hl' : s * G (a * lower j) < 0 := lt_trans hl (neg_neg_of_pos (by positivity))
  have hr' : 0 < s * G (a * upper j) := lt_trans (by positivity) hr
  obtain ⟨v,hv,hzero⟩ := Exterior.exists_zero hab' hc hl' hr'
  have hv' := Ioo_subset_Icc_self hv
  refine ⟨v,hv,hzero,?_,?_⟩
  · intro eq
    have hh := slopes v hv'
    rw [eq,mul_zero] at hh
    exact lt_irrefl _ hh
  · intro x hx hzero'
    apply hm.injOn hx hv'
    simp only [U,hzero,hzero']

/-- A different interior simple zero in each of the seven closed brackets. -/
theorem Expansion.seven (h : Expansion G c) :
    ∃ w : Fin 7 → ℝ, Function.Injective w ∧ ∀ j, ShortRoot G j (w j) := by
  choose w hw using h.short_root
  have ha : StrictAnti w := by
    intro j k hjk
    exact (hw k).window.2.trans ((ChordSigns.small_separation scale_pos hjk).trans (hw j).window.1)
  exact ⟨w,ha.injective,hw⟩


end
end Dyadic.Series
