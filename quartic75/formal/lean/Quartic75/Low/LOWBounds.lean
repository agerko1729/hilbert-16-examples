import Quartic75.Low.LOWCorrection
import Quartic75.Low.LOMidIntegral
import Quartic75.Low.LOBounds

/-!
# Integrated W bounds at the four low central windows

The elementary density at the ellipse controls the first two windows.
At the last two, each half integral equals a truncated ellipse integral
plus the two positive corrections in `integrate`.
-/

namespace LowChord.West
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m

variable {F L R : ℝ}

lemma w_order {u l x r : ℝ} (hx : u ≤ l) (hr : x ≤ r) :
    (∫ s in l..x, Mid.W₀ s) ≤ ∫ s in u..r, Mid.W₀ s := by
  have hl := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hx (fun s => (w_pos s).le)
  have hu := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hr (fun s => (w_pos s).le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (w_cont.intervalIntegrable u x)
    (w_cont.intervalIntegrable x r),← intervalIntegral.integral_add_adjacent_intervals
    (w_cont.intervalIntegrable u l) (w_cont.intervalIntegrable l x)]
  linarith only [hl,hu]

theorem d_small (h : Ends L R) (ht : Real.exp F ≤ 3/1000) :
    55899 ≤ (∫ s in L..R, D false F s) ∧ (∫ s in L..R, D false F s) ≤ 56201 := by
  rcases h with ⟨hl,hl',hr,hr'⟩
  have hh := abs_le.mp (Mid.w_bound (L:=L) (R:=R) ht
    (by linarith only [hl]) (by linarith only [hr']) (by linarith only [hl',hr])).1
  have hlo : Mid.jL 0 ≤ ∫ s in L..R, Mid.W₀ s := by
    rw [split w_cont w_even,Mid.jL,Mid.J]
    exact add_le_add (w_order le_rfl hr) (w_order le_rfl (by linarith only [hl']))
  have hhi : (∫ s in L..R, Mid.W₀ s) ≤ Mid.jU 0 := by
    rw [split w_cont w_even,Mid.jU,Mid.J]
    exact add_le_add (w_order le_rfl (by linarith only [hr'])) (w_order le_rfl (by linarith only [hl]))
  constructor <;> linarith only [hlo,hhi,hh.1,hh.2,Mid.jL₀,Mid.jU₀]

def extra (F r : ℝ) := (∫ s in 0..r, corr F s) + (∫ s in 0..r, gap F s)

lemma extra_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ extra F r :=
  add_nonneg (intervalIntegral.integral_nonneg_of_forall hr (corr_pos F))
    (intervalIntegral.integral_nonneg_of_forall hr (gap_pos F))

lemma whole (F L R : ℝ) : (∫ s in L..R, D false F s) =
    Mid.J (w F 0) (w F R) (w F (-L)) + extra F R + extra F (-L) := by
  rw [split (Ds_cont false F) (D_even F),integrate,integrate,Mid.J,extra,extra]
  ring

lemma base_lower {l : ℝ} (h : Ends L R) (hl : w F 0 ≤ l) :
    Mid.jL l ≤ Mid.J (w F 0) (w F R) (w F (-L)) := by
  unfold Mid.jL Mid.J
  apply add_le_add (w_order hl (h.2.2.1.trans (sw F R)))
  exact w_order hl (by linarith only [h.2.1,sw F (-L)])

lemma base_upper {l : ℝ} (h : Ends L R) (ht : Real.exp F ≤ 11413/10^5) (hl : l ≤ w F 0) :
    Mid.J (w F 0) (w F R) (w F (-L)) ≤ Mid.jU l := by
  unfold Mid.jU Mid.J
  apply add_le_add (w_order hl (mark_R ht (by linarith only [h.2.2.1]) h.2.2.2))
  exact w_order hl (mark_L ht (by linarith only [h.2.1]) (by linarith only [h.1]))

theorem d36 (h : Ends L R) (ht : Real.exp F = 36/1000) :
    20000 ≤ ∫ s in L..R, D false F s := by
  rw [whole]
  have hb := Mid.jL32.trans (base_lower h (w36 ht))
  have hr := extra_nonneg (F:=F) (r:=R) (by linarith only [h.2.2.1])
  have hl := extra_nonneg (F:=F) (r:=-L) (by linarith only [h.2.1])
  linarith only [hr,hl,hb]

lemma upper44 {r : ℝ} (ht : Real.exp F = 44/1000) (hl : 2/100 ≤ r) (hu : r ≤ 284/1000) :
    extra F r ≤ r*900 + 55 := by
  unfold extra
  apply add_le_add _ (up_mid (by linarith only [ht]) ht.le hl hu)
  exact int_upper (by linarith only [hl]) (corr_cont F)
    (fun s hs => corr_mid ht ⟨hs.1,hs.2.trans hu⟩)

theorem d44 (h : Ends L R) (ht : Real.exp F = 44/1000) :
    (∫ s in L..R, D false F s) ≤ 15900 := by
  rw [whole]
  have hb := (base_upper h (by linarith only [ht]) (w44 ht 0)).trans Mid.jU41
  rcases h with ⟨hl,hl',hr,hr'⟩
  have hA := upper44 (r:=R) ht (by linarith only [hr]) (by linarith only [hr'])
  have hB := upper44 (r:=-L) ht (by linarith only [hl']) (by linarith only [hl])
  linarith only [hb,hA,hB,hl,hr']

lemma upper11 {r : ℝ} (ht : Real.exp F = 11/100) (hl : 76/1000 ≤ r) (hu : r ≤ 284/1000) :
    extra F r ≤ r*120 + 7 := by
  unfold extra
  apply add_le_add _ (up_high ht.ge (by linarith only [ht]) hl hu)
  exact int_upper (by linarith only [hl]) (corr_cont F)
    (fun s hs => corr_high ht ⟨hs.1,hs.2.trans hu⟩)

theorem d11 (h : Ends L R) (ht : Real.exp F = 11/100) :
    (∫ s in L..R, D false F s) ≤ 3469 := by
  rw [whole]
  have hb := (base_upper h (by linarith only [ht]) (w11 ht 0)).trans Mid.jU87
  rcases h with ⟨hl,hl',hr,hr'⟩
  have hA := upper11 (r:=R) ht (by linarith only [hr]) (by linarith only [hr'])
  have hB := upper11 (r:=-L) ht (by linarith only [hl']) (by linarith only [hl])
  linarith only [hb,hA,hB,hl,hr']

lemma lower11413 {r : ℝ} (ht : Real.exp F = 11413/10^5) (hr : 89995/10^6 ≤ r) :
    77/10 ≤ extra F r := by
  unfold extra
  have hg := low_high (by linarith only [ht]) ht.le hr
  have hc := lower_last (r:=r) ht (by linarith only [hr])
  linarith only [hg,hc]

theorem d11413 (h : Ends L R) (ht : Real.exp F = 11413/10^5) :
    3116 ≤ ∫ s in L..R, D false F s := by
  rw [whole]
  have hb := Mid.jL89275.trans (base_lower h (w11413 ht))
  have hA := lower11413 ht h.2.2.1
  have hB := lower11413 (r:=-L) ht (by linarith only [h.2.1])
  linarith only [hb,hA,hB]

#print axioms gap_mid
#print axioms gap_high
#print axioms d_small
#print axioms d36
#print axioms d44
#print axioms d11
#print axioms d11413

end
end LowChord.West
