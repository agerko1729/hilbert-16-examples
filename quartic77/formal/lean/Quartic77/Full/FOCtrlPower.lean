import Quartic77.Full.FOCtrlCoeff
import Quartic77.Full.FOScalarBase

/-! # Exponent estimates for the angular pullback -/
namespace Full77.Ctrl
noncomputable section
set_option autoImplicit false
variable {f g : Bool → ℝ → ℝ → ℝ} {m n l : ℕ} {C k : ℝ}

theorem power (h : m ≤ n) : (10:ℝ)^m ≤ 10^n := pow_le_pow_right₀ (by norm_num) h

theorem pack (h : Ctrl f C) (n : ℕ) (hc : C ≤ 10^n) : Ctrl f (10^n) := h.mono hc

theorem pmono (h : Ctrl f (10^m)) (hd : m ≤ n) : Ctrl f (10^n) := h.mono (power hd)

private lemma addm (hl : m < l) (hr : n < l) : (10:ℝ)^m + 10^n ≤ 10^l := by
  have hm := power (show m+1 ≤ l by omega)
  have hn := power (show n+1 ≤ l by omega)
  rw [pow_succ] at hm hn
  linarith only [hm,hn,pow_nonneg (show 0 ≤ (10:ℝ) by norm_num) l]

theorem padd (h : Ctrl f (10^m)) (w : Ctrl g (10^n)) :
    Ctrl (fun b x t => f b x t+g b x t) (10^(max m n+1)) :=
  (h.add w).mono (addm (by omega) (by omega))

theorem psub (h : Ctrl f (10^m)) (w : Ctrl g (10^n)) :
    Ctrl (fun b x t => f b x t-g b x t) (10^(max m n+1)) :=
  (h.sub w).mono (addm (by omega) (by omega))

theorem pmul (h : Ctrl f (10^m)) (w : Ctrl g (10^n)) :
    Ctrl (fun b x t => f b x t*g b x t) (10^(m+n+1)) := by
  refine (h.mul w).mono ?_
  rw [mul_assoc,← pow_add,pow_succ']
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem psq (h : Ctrl f (10^n)) : Ctrl (fun b x t => (f b x t)^2) (10^(n+n+1)) := by
  simpa only [pow_two] using h.pmul h

theorem pinv (h : Ctrl f (10^n)) (hk : 0 < k) (hb : ∀ b t x, x ∈ strip → 1/k ≤ f b t x)
    (hl : 16*(k+1)^3 ≤ 10^l) : Ctrl (fun b x t => (f b x t)⁻¹) (10^(2*n+l)) := by
  refine (h.inv hk hb).mono ?_
  have hp : 1 ≤ (10:ℝ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 4*(k+1)^3*(2*10^n)^2 := by gcongr; linarith only [hp]
    _ = 16*(k+1)^3*((10:ℝ)^n)^2 := by ring
    _ ≤ (10:ℝ)^l*(10^n)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem bounds (h : Ctrl f C) (hc : C ≤ G^90) : Scalar.Bounds f := by
  have hh := h.mono hc
  have ht := suppressed (m:=90) (n:=50) (by decide)
  exact ⟨hh.smooth,hh.size,hh.slope,fun s x y hx hy he => (hh.close s x y hx hy he).trans ht,
    fun s x y hx hy he => (hh.closeSlope s x y hx hy he).trans ht⟩

theorem toG (h : Ctrl f (10^n)) (hn : n ≤ 20000) : Ctrl f G := h.mono (G_ge n (le_trans hn (by decide)))

theorem G_bounds (h : Ctrl f G) : Scalar.Bounds f :=
  h.bounds (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 90))

theorem small_product {v x : ℝ} (hv : |v| ≤ eps) (hx : |x| ≤ G) : |v*x| ≤ 1/10 := by
  rw [abs_mul]
  have hh := mul_le_mul hv hx (abs_nonneg _) eps_pos.le
  have hg : G ≤ Scalar.M := by simpa only [Scalar.M,pow_one] using G_mono (by decide : 1 ≤ 90)
  exact hh.trans ((mul_le_mul_of_nonneg_left hg eps_pos.le).trans
    (Scalar.speed.trans (by linarith only [tiny_small])))

theorem step_small (b : Bool) : |step b| ≤ eps := by
  cases b
  · simpa [step] using eps_pos.le
  · simp only [step,if_true,abs_of_pos eps_pos,le_refl]

end
end Full77.Ctrl
