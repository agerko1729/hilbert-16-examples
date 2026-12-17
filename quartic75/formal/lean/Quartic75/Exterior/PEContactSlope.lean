import Quartic75.Exterior.PEContact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Transversality of the four earlier peak contacts -/
namespace PeakEarly
noncomputable section
open Quartic75 Dyadic Set Filter
open scoped Topology
open PKChord.Move (gap det)
open PKChord (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

def wallRate (u : ℝ) := m*Q u*K u/den u
def turnRate (u : ℝ) := m*gap u*u/det u

namespace Locate

theorem pos_a (ht : Good F) : 0 < a F := ht.turns.pos
theorem pos_b (ht : Good F) : 0 < b F := ht.turns.pos.trans ht.turns.order
theorem pos_gap (hu : u < A) : 0 < gap u := by rw [gap_eq]; exact mul_pos Peak75.Coords.q_pos (sub_pos.mpr hu)
theorem gap_a (ht : Good F) : 3 ≤ gap (a F) := by
  have h : 34/100 ≤ 1-a F := by linarith only [ht.zl,ht.lower]
  have hh := mul_le_mul Peak75.q_bounds.1.le h (by norm_num) Peak75.Coords.q_pos.le
  change 3 ≤ q*(1-a F)-1
  linarith only [hh]
theorem gap_b (ht : Good F) : gap (b F) ≤ 13/10^100 := by
  rw [gap_eq]
  have hh := mul_le_mul Peak75.q_bounds.2.le (show A-b F ≤ 1/10^100 by linarith only [ht.crest.1])
    (sub_pos.mpr ht.crest.2).le (by norm_num)
  linarith only [hh]

theorem a_lower (ht : Good F) : 1 ≤ det (a F) ∧ m*gap (a F) ≤ 2*det (a F) := by
  have hl := mul_le_mul Chart.m_bounds.1.le (gap_a ht) (by norm_num) Chart.m_pos.le
  have hu := mul_le_mul Peak75.q_bounds.2.le (ht.lower.trans ht.zl).le ht.turns.pos.le (by norm_num)
  change 1 ≤ m*gap (a F)-q*a F ∧ m*gap (a F) ≤ 2*(m*gap (a F)-q*a F)
  constructor <;> linarith only [hl,hu]

theorem b_upper (ht : Good F) : det (b F) ≤ -1 := by
  have hl := mul_le_mul Peak75.q_bounds.1.le (ht.yr.trans ht.upper).le (by norm_num) Peak75.Coords.q_pos.le
  have hu := mul_le_mul Chart.m_bounds.2.le (gap_b ht) (pos_gap ht.crest.2).le (by norm_num)
  change m*gap (b F)-q*b F ≤ -1
  linarith only [hl,hu]

theorem kp_size (h1 : -1 ≤ u) (h2 : u ≤ 0) : 16/10 ≤ K' u ∧ K' u ≤ 9 := by
  unfold K'
  have hu := mul_nonpos_of_nonneg_of_nonpos Contact.a_pos.le h2
  have hl := mul_le_mul_of_nonneg_left h1 Contact.a_pos.le
  constructor <;> linarith only [hu,hl,MidChord.Wall.a_bound,MidChord.Wall.b_bound.1,MidChord.Wall.b_bound.2]

theorem l_upper (ht : Good F) : den (l F) ≤ -1 ∧ m*(-K (l F)) ≤ 2*(-den (l F)) := by
  have hl := (kl (Ioo_subset_Icc_self ht.left)).1
  have hs := kp_size (u:=l F) (by linarith only [ht.left.1]) (by linarith only [ht.left.2])
  have hu := mul_le_mul (ql (Ioo_subset_Icc_self ht.left)).2.le hs.2 (by linarith only [hs.1]) (by norm_num)
  have hh := mul_le_mul Chart.m_bounds.1.le hl.le (by norm_num) Chart.m_pos.le
  have hv : 1 ≤ Q' (l F) := by unfold Q'; linarith only [ht.left.2]
  have hm := mul_le_mul_of_nonneg_left hv (mul_nonneg Chart.m_pos.le (by linarith only [hl] : 0 ≤ -K (l F)))
  change Q (l F)*K' (l F)+m*K (l F)*Q' (l F) ≤ -1 ∧
    m*(-K (l F)) ≤ 2*(-(Q (l F)*K' (l F)+m*K (l F)*Q' (l F)))
  constructor <;> linarith only [hu,hh,hm]

theorem r_lower (ht : Good F) : 1 ≤ den (r F) := by
  have hl := (kr (Ioo_subset_Icc_self ht.right)).2
  have hr : -1 ≤ r F := by linarith only [ht.right.1,LowChord.ep_left.1]
  have hs := kp_size hr ht.contacts.neg.le
  have hu := mul_le_mul (qr (Ioo_subset_Icc_self ht.right)).1.le hs.1 (by norm_num) ht.contacts.right.1.le
  have hh := mul_le_mul Chart.m_bounds.2.le hl (neg_nonneg.mpr ht.contacts.right.2.le) (by norm_num)
  have hv : 0 ≤ Q' (r F) ∧ Q' (r F) ≤ 2 := by unfold Q'; constructor <;> linarith only [hr,ht.contacts.neg]
  have hm := mul_le_mul hh hv.2 hv.1 (by positivity)
  change 1 ≤ Q (r F)*K' (r F)+m*K (r F)*Q' (r F)
  linarith only [hu,hm]

/-- The scalar inverse is twice continuously differentiable. -/
theorem branch {f : ℝ → ℝ} {d : ℝ} (hf : ContDiffAt ℝ 2 f u) (hd : HasDerivAt f d u)
    (hn : d ≠ 0) (he : f u = F) :
    ∃ g : ℝ → ℝ, g F = u ∧ ContDiffAt ℝ 2 g F ∧ HasDerivAt g d⁻¹ F ∧ ∀ᶠ v in 𝓝 F, f (g v) = v := by
  subst F
  have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hs := hf.hasStrictDerivAt h₂
  rw [hd.deriv] at hs
  exact ⟨hs.localInverse _ _ _ hn,(hs.eventually_left_inverse hn).self_of_nhds,
    hf.to_localInverse (hd.hasFDerivAt_equiv hn) h₂,(hs.to_localInverse hn).hasDerivAt,
    hs.eventually_right_inverse hn⟩

end Locate
end
end PeakEarly
