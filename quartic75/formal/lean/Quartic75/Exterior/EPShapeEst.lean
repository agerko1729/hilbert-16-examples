import Quartic75.Exterior.EPShapeEdge
import Quartic75.Exterior.EPVal

/-! # Transfer of radial growth to the desingularized peak charts -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

structure Control : Prop where
  val : ∀ j, Val j (B j) (G^20)
  fst : ∀ j, Val j (fun b => d1 (B j b)) (G^20)
  snd : ∀ j, Val j (fun b => d2 (B j b)) (G^20)

lemma coord_pair {f : FN} (h : Val j f (G^20)) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    PairBound tiny (G^21) (f true (V s r) (X j true s r)) (f false (V s r) (X j false s r)) := by
  have hp := h.pair true false (A_tile' hr ha true) (A_tile' hr ha false)
  have he : tiny+|V s r-V s r|+|X j true s r-X j false s r| ≤ G*tiny := by
    rw [sub_self,abs_zero,add_zero]
    have hl := (Xpair j s hr).close
    have hu := mul_le_mul_of_nonneg_right (G_ge 7 (by decide)) tiny_pos.le
    linarith only [hl,hu,tiny_pos]
  refine ⟨hp.left.trans (G_mono (by decide)),hp.right.trans (G_mono (by decide)),hp.close.trans ?_⟩
  calc
    _ ≤ G^20*(G*tiny) := mul_le_mul_of_nonneg_left he (pow_nonneg G_pos.le _)
    _ = G^21*tiny := by ring

lemma absorption : 2*G^21*1 + 2*G^21*10^7 + 2*1000*1 ≤ G^25 := by
  have hl : 1 ≤ G^21 := one_le_pow₀ G_one
  have hi : 10^8*G^21 ≤ G^25 := (G_step (G_ge 8 (by decide)) 21).trans (G_mono (by decide))
  linarith only [hl,hi]

theorem Control.value (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r-A j false s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.val j) hr ha
  have h₂ := dpair j (vy s hr).2
  have he : G^21+1000 ≤ G^25 := by linarith only [absorption,pow_pos G_pos 21]
  exact ((h₁.add h₂).mono tiny_pos.le he).close

theorem Control.slope (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r-d2 (A j false) s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.fst j) hr ha
  have h₂ := coord_pair (h.snd j) hr ha
  have h₃ := dypair j (vy s hr).2
  have hc := Cap75.PairBound.equal tiny_pos.le (Real.abs_cos_le_one s)
  have hs := Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s)
  have hu := Xrpair j s hr
  rw [A_r_of_tile (A_tile' hr ha true),A_r_of_tile (A_tile' hr ha false)]
  exact ((((h₁.mul hc).add (h₂.mul hu)).add (h₃.mul hs)).mono tiny_pos.le absorption).close

lemma minute : G^25*tiny ≤ 1/10^8 := by
  have h := suppressed (m:=25) (n:=1) (by decide)
  rw [pow_one] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 8 (by decide)))

theorem Control.lower (h : Control) (hr : r ∈ rr) (ha : A j b s r ∈ Icc (3/10^6:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := by
  have g := grow (A_tile' hr ha.2 false)
  have hf : 2/10^6 ≤ A j false s r := by
    cases b
    · linarith only [ha.1]
    · linarith only [ha.1,le_of_abs_le (h.value hr ha.2),minute]
  have hq : 2/10^7 ≤ d2 (A j false) s r := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ r by linarith only [hr.1])
    linarith only [hh,hf,g,hr.2]
  cases b
  · linarith only [hq]
  · linarith only [hq,(abs_le.mp (h.slope hr ha.2)).1,minute]

theorem Control.est (h : Control) : Est where
  continuous j b := Polar.continuous (Energy.continuous j b)
  smooth ht := Polar.smooth (Energy.smooth ht)
  A_tile hr ha := Peak75.A_tile hr ha
  A_tile' hr ha b' := Peak75.A_tile' hr ha b'
  A_lower hr ha := h.lower hr ha
  A_close hr ha := h.value hr ha
  A_deriv_close hr ha := h.slope hr ha
  A_top := top
  A_bottom := bottom

end Shape

end
end Peak75
