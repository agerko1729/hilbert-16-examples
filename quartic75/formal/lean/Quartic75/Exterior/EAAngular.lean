import Quartic75.Exterior.EACtrl
import Quartic75.Flow.LMPolarDeriv

/-! # Estimates using powers of a common lower bound for the reciprocal ellipse distance -/
namespace Annular75
noncomputable section
set_option autoImplicit false

def fine : ℝ := G^30*tiny
def broad : ℝ := G^65*tiny

lemma fine_nonneg : 0 ≤ fine := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
lemma broad_nonneg : 0 ≤ broad := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le
lemma fine_le_broad : fine ≤ broad := mul_le_mul_of_nonneg_right (G_mono (by decide)) tiny_pos.le
lemma fine_large : G^26*tiny ≤ fine := mul_le_mul_of_nonneg_right (G_mono (by decide)) tiny_pos.le
lemma tiny_fine : tiny ≤ fine := le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one)

variable {j : Bool} {f : FN} {u v : FN₁} {x y e E C D a₀ b₀ : ℝ}

theorem Ctrl.curve (h : Ctrl j f C)
    (hu : Twin e a₀ u x y) (hv : Twin e b₀ v x y)
    (he : 0 ≤ e) (heE : e ≤ E) (hclose : tiny+(a₀+b₀)*e ≤ E)
    (ht : tile j (u true x) (v true x)) (ht' : tile j (u false y) (v false y)) :
    Twin E (C + 2*C*(a₀+b₀)) (fun b z => f b (u b z) (v b z)) x y := by
  have he' : 0 ≤ E := he.trans heE
  have h₁ := h.val.nonneg
  have h₂ := hu.val.nonneg
  have h₃ := hv.val.nonneg
  have hc : tiny+|u true x - u false y|+|v true x - v false y| ≤ E := by
    linarith only [hu.val.close,hv.val.close,hclose]
  have hd := Cap75.along ((h.smooth true _ _ ht).differentiableAt (by norm_num))
    hu.left.hasDerivAt hv.left.hasDerivAt
  have hd' := Cap75.along ((h.smooth false _ _ ht').differentiableAt (by norm_num))
    hu.right.hasDerivAt hv.right.hasDerivAt
  refine Cap75.Twin.of_der hd hd' ?_ ?_
  · exact ((h.val.pair true false ht ht').enlarge hc).mono he' (le_add_of_nonneg_right (by positivity))
  · have a₁ := (h.fst.pair true false ht ht').enlarge hc
    have b₁ := (h.snd.pair true false ht ht').enlarge hc
    exact ((a₁.mul (hu.der.enlarge heE)).add (b₁.mul (hv.der.enlarge heE))).mono he' (by linarith)

theorem Ctrl.angular (h : Ctrl j f (G^20))
    (hu : Twin (G^26*tiny) (10^2) u x y) (hv : Twin (G^26*tiny) (10^52) v x y)
    (ht : tile j (u true x) (v true x)) (ht' : tile j (u false y) (v false y)) :
    Twin fine (G^21) (fun b z => f b (u b z) (v b z)) x y := by
  have hp := tiny_pos
  have hg := G_pos
  have hh : tiny ≤ G^26*tiny := le_mul_of_one_le_left hp.le (one_le_pow₀ G_one)
  have hi : 10^53*G^26 ≤ G^30 := (G_step (G_ge 53 (by decide)) 26).trans (G_mono (by decide))
  have he : tiny+(10^2+10^52)*(G^26*tiny) ≤ fine := by
    unfold fine
    linarith only [hp, hh, mul_le_mul_of_nonneg_right hi hp.le]
  have ha : 10^53*G^20 ≤ G^21 := G_step (G_ge 53 (by decide)) 20
  exact (h.curve hu hv (by positivity) fine_large he ht ht').mono fine_nonneg
    (by linarith only [h.val.nonneg,ha])

theorem _root_.Cap75.Twin.annul_mul {m n : ℕ}
    (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(m+n+1)) (fun b t => u b t * v b t) x y := by
  apply (h.mul g fine_nonneg).mono fine_nonneg
  rw [mul_assoc,← pow_add]
  exact G_step (le_trans (by norm_num) G_ten) _

private theorem powMax (m n : ℕ) : G^m + G^n ≤ G^(max m n + 1) := by
  calc
    _ ≤ 2*G^(max m n) := by
      rw [two_mul]; exact add_le_add (G_mono (le_max_left _ _)) (G_mono (le_max_right _ _))
    _ ≤ _ := G_step (le_trans (by norm_num) G_ten) _

theorem _root_.Cap75.Twin.annul_add {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(max m n+1)) (fun b t => u b t + v b t) x y :=
  (h.add g).mono fine_nonneg (powMax m n)
theorem _root_.Cap75.Twin.annul_sub {m n : ℕ} (h : Twin fine (G^m) u x y) (g : Twin fine (G^n) v x y) :
    Twin fine (G^(max m n+1)) (fun b t => u b t - v b t) x y :=
  (h.sub g).mono fine_nonneg (powMax m n)

theorem inverse_pair {z w : ℝ} (h : PairBound fine (G^29) z w)
    (hz : 1/10^8 ≤ z) (hw : 1/10^8 ≤ w) :
    PairBound broad (10^8) z⁻¹ w⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := h.inv_bounds (by positivity) hz hw
  refine ⟨h₁,h₂,h₃.trans ?_⟩
  have hi : 10^8*G^59 ≤ G^65 := (G_step (G_ge 8 (by decide)) 59).trans (G_mono (by decide))
  unfold fine broad
  calc
    _ = 10^8*(10^8*G^59)*tiny := by ring
    _ ≤ 10^8*G^65*tiny := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by positivity)) tiny_pos.le
    _ = _ := by ring

end
end Annular75
