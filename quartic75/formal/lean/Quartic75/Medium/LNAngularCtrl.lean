import Quartic75.Medium.LNTwin
import Quartic75.Medium.LNPolarDeriv
import Quartic75.Medium.LNCtrl

/-! # Estimates on the angular coordinate functions and their compositions -/
namespace Mid75
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512

def fine : ℝ := 10^190*tiny
def broad : ℝ := 10^400*tiny

lemma fine_nonneg : 0 ≤ fine := mul_nonneg (by positivity) tiny_pos.le
lemma broad_nonneg : 0 ≤ broad := mul_nonneg (by positivity) tiny_pos.le

lemma fine_le_broad : fine ≤ broad := mul_le_mul_of_nonneg_right (by norm_num) tiny_pos.le
lemma fine_large : 10^180*tiny ≤ fine := mul_le_mul_of_nonneg_right (by norm_num) tiny_pos.le

variable {f : FN} {u v : FN₁} {x y e E C D a₀ b₀ : ℝ}

theorem Ctrl.curve (h : Ctrl f C)
    (hu : Twin e a₀ u x y) (hv : Twin e b₀ v x y)
    (he : 0 ≤ e) (heE : e ≤ E) (hclose : tiny+(a₀+b₀)*e ≤ E)
    (ht : tile (u true x) (v true x)) (ht' : tile (u false y) (v false y)) :
    Twin E (C + 2*C*(a₀+b₀)) (fun b z => f b (u b z) (v b z)) x y := by
  have he' : 0 ≤ E := he.trans heE
  have h₁ := h.val.nonneg
  have h₂ := hu.val.nonneg
  have h₃ := hv.val.nonneg
  have hc : tiny+|u true x - u false y|+|v true x - v false y| ≤ E := by
    linarith only [hu.val.close,hv.val.close,hclose]
  have hd := along ((h.smooth true _ _ ht).differentiableAt (by norm_num))
    hu.left.hasDerivAt hv.left.hasDerivAt
  have hd' := along ((h.smooth false _ _ ht').differentiableAt (by norm_num))
    hu.right.hasDerivAt hv.right.hasDerivAt
  refine Twin.of_der hd hd' ?_ ?_
  · exact ((h.val.pair true false ht ht').enlarge hc).mono he' (le_add_of_nonneg_right (by positivity))
  · have a₁ := (h.fst.pair true false ht ht').enlarge hc
    have b₁ := (h.snd.pair true false ht ht').enlarge hc
    exact ((a₁.mul (hu.der.enlarge heE)).add (b₁.mul (hv.der.enlarge heE))).mono he' (by linarith)

theorem Ctrl.angular (h : Ctrl f C)
    (hu : Twin (10^180*tiny) (10^2) u x y) (hv : Twin (10^180*tiny) (10^4) v x y)
    (ht : tile (u true x) (v true x)) (ht' : tile (u false y) (v false y)) :
    Twin fine (C*10^5) (fun b z => f b (u b z) (v b z)) x y := by
  have hp := tiny_pos
  have he : tiny+(10^2+10^4)*(10^180*tiny) ≤ fine := by
    unfold fine
    linarith only [hp]
  exact (h.curve hu hv (by positivity) fine_large he ht ht').mono fine_nonneg
    (by linarith only [h.val.nonneg])

theorem Twin.gmul {m n : ℕ}
    (h : Twin fine (10^m) u x y) (g : Twin fine (10^n) v x y) :
    Twin fine (10^(m+n+1)) (fun b t => u b t * v b t) x y := by
  apply (h.mul g fine_nonneg).mono fine_nonneg
  rw [pow_succ, pow_add]
  nlinarith only [mul_pos (show 0 < (10:ℝ)^m by positivity) (show 0 < (10:ℝ)^n by positivity)]

private theorem powMax (m n : ℕ) : (10:ℝ)^m + 10^n ≤ 10^(max m n + 1) := by
  have h1 : (10:ℝ)^m ≤ 10^(max m n) := by gcongr; norm_num; exact le_max_left _ _
  have h2 : (10:ℝ)^n ≤ 10^(max m n) := by gcongr; norm_num; exact le_max_right _ _
  rw [pow_succ]
  linarith [show 0 ≤ (10:ℝ)^(max m n) by positivity]

theorem Twin.gadd {m n : ℕ} (h : Twin fine (10^m) u x y) (g : Twin fine (10^n) v x y) :
    Twin fine (10^(max m n+1)) (fun b t => u b t + v b t) x y :=
  (h.add g).mono fine_nonneg (powMax m n)
theorem Twin.gsub {m n : ℕ} (h : Twin fine (10^m) u x y) (g : Twin fine (10^n) v x y) :
    Twin fine (10^(max m n+1)) (fun b t => u b t - v b t) x y :=
  (h.sub g).mono fine_nonneg (powMax m n)

theorem inverse_pair {z w : ℝ} (h : PairBound fine (10^150) z w)
    (hz : 1/10^7 ≤ z) (hw : 1/10^7 ≤ w) :
    PairBound broad (10^7) z⁻¹ w⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := h.inv_bounds (by positivity) hz hw
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  unfold fine broad
  linarith only [tiny_pos]

end
end Mid75
