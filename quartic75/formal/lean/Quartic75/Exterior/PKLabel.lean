import Quartic75.Exterior.PKSecant
import Quartic75.Exterior.EPNominalCount

/-! # Transport of peak brackets from logarithmic turn to deficit -/
namespace PKChord
open Set Quartic75
open Peak75.Nominal (test)
noncomputable section
set_option autoImplicit false

def Curvature : Prop := ∀ (j : Bool) (l : ℝ), Good l →
  DifferentiableAt ℝ (deriv (N j)) l ∧ |deriv (deriv (N j)) l| ≤ 10^35

variable {j : Bool} {l : ℝ}

theorem Good.n_der (hl : Good l) (hh : h l ∈ Peak75.Scalar.launch j) :
    HasDerivAt (N j) (N j l + tau l * (deriv (test j) (h l) * deriv h l)) l :=
  (Real.hasDerivAt_exp l).mul
    ((Peak75.Nominal.smooth hh).differentiableAt_one.hasDerivAt.comp l
      (h_der (b_pos_of_scale hl.scale)).differentiableAt.hasDerivAt)

theorem Good.net_le (hl : Good l) (hh : h l ∈ Peak75.Scalar.launch j) :
    |deriv (N j) l - N j l| ≤ |deriv (test j) (h l)| := by
  rw [(hl.n_der hh).deriv,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (tau_pos l)]
  have hs : tau l ≤ 1 := by linarith only [hl.scale]
  exact (mul_le_of_le_one_left (by positivity) hs).trans
    (mul_le_of_le_one_right (abs_nonneg _) hl.h_slope)

private theorem bound (n : ℕ) (hn : n ≤ 20000) : 1/Peak75.G ≤ 1/10^n :=
  one_div_le_one_div_of_le (by positivity) (Peak75.G_ge n hn)

namespace Bracket
variable (B : Bracket j)

private theorem unweight {s : ℝ} (hl : Good l) (hs : margin B.tier < s*N j l) :
    1/Peak75.G < s*test j (h l) := by
  have hr : tau l ≤ 1 := by linarith only [hl.scale]
  rw [N,mul_left_comm] at hs
  have he : 0 < tau l*(s*test j (h l)) :=
    (lt_of_lt_of_le (by positivity) B.margin_min).trans hs
  have hp : 0 ≤ s*test j (h l) := (pos_of_mul_pos_right he (tau_pos l).le).le
  exact ((bound 126 (by decide)).trans B.margin_min).trans_lt
    (hs.trans_le (mul_le_of_le_one_left hp hr))

theorem left : (-B.sign)*test j (h B.hi) < -(1/Peak75.G) := by
  rw [neg_mul]
  exact neg_lt_neg (B.unweight B.good_hi B.pos)

theorem right : 1/Peak75.G < (-B.sign)*test j (h B.lo) := by
  apply B.unweight B.good_lo
  rw [neg_mul]
  linarith only [B.neg]

theorem slope_h (W : Curvature) {t : ℝ} (ht : t ∈ Icc (h B.hi) (h B.lo)) :
    1/Peak75.G < |deriv (test j) t| := by
  have hc : ContinuousOn h (Icc B.lo B.hi) := fun s hs =>
    (h_der (b_pos_of_scale (B.good _ hs).scale)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' B.ordered.le hc ht
  have hN := B.net_slope (fun l hl => ((B.good _ hl).n_der (B.mem hl)).differentiableAt)
    (fun l hl => (W j l (B.good l hl)).1) (fun l hl => (W j l (B.good l hl)).2) hs
  exact (bound 43 (by decide)).trans_lt (hN.trans_le ((B.good _ hs).net_le (B.mem hs)))

end Bracket

def windows (W : Curvature) {n : ℕ} (b : Fin n → Bracket j)
    (hs : ∀ {i k}, i < k → (b k).hi < (b i).lo) : Peak75.WindowData j n where
  lo i := h (b i).hi
  hi i := h (b i).lo
  sign i := -(b i).sign
  abs_sign i := by rw [abs_neg,(b i).abs_sign]
  windows i := ⟨(b i).mem_hi.1,h_anti (b i).good_lo.scale (b i).good_hi.scale (b i).ordered,(b i).mem_lo.2⟩
  separated := fun {i k} hik => h_anti (b k).good_hi.scale (b i).good_lo.scale (hs hik)
  left i := (b i).left
  right i := (b i).right
  slope i _ hi := (b i).slope_h W hi

#print axioms windows
end
end PKChord

