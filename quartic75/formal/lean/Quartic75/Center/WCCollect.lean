import Quartic75.Center.WCVerifyBase

namespace WideChord.Check
open MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false

theorem WallValid.single {s : WallData} (h : WallValid s) {j : ℤ} (hj : integral s.prim = j) :
    WSum 1 s.l.value s.r.value (val j) := by
  rw [← hj]; exact h.sum

theorem ArcValid.single {s : ArcData} (h : ArcValid s) {j : ℤ} (hj : integral s.prim = j) :
    ASum 1 s.l.value s.r.value s.ki.value s.kf.value (val j) := by
  rw [← hj]; exact h.sum

theorem val_add (v w : ℤ) : val (v+w) = val v + val w := by
  unfold val; rw [Int.cast_add,add_div]

theorem wplus {n m : ℕ} {l r s : ℝ} {v w : ℤ}
    (hl : WSum n l r (val v)) (hr : WSum m r s (val w)) :
    WSum (n+m) l s (val (v+w)) := by
  rw [val_add]; exact hl.add hr

theorem aplus {n m : ℕ} {l r s ki km kf : ℝ} {v w : ℤ}
    (hl : ASum n l r ki km (val v)) (hr : ASum m r s km kf (val w)) :
    ASum (n+m) l s ki kf (val (v+w)) := by
  rw [val_add]; exact hl.add hr

end
end WideChord.Check
