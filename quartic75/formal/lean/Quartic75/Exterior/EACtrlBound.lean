import Quartic75.Exterior.EACtrlInv2

/-! # Bounds for arithmetic at two derivative orders

The second derivatives may cost several additional powers of the first-order
bound. Keeping the two estimates separate avoids amplifying this cost whenever
a reciprocal is used.
-/
namespace Annular75
open Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

structure Bound (j : Bool) (f : FN) (n : ℕ) : Prop where
  first : Ctrl j f (10^n)
  both : Ctrl2 j f (10^(6*n))

namespace Bound
variable {j : Bool} {f g : FN} {m n l : ℕ}

theorem power (h : m ≤ n) : (10:ℝ)^m ≤ 10^n := pow_le_pow_right₀ (by norm_num) h

theorem mono (h : Bound j f m) (hd : m ≤ n) : Bound j f n :=
  ⟨h.first.mono (power hd),h.both.mono (power (by omega))⟩

theorem of_ctrl (h : Ctrl2 j f (10^n)) : Bound j f n :=
  ⟨h.ctrl0,h.mono (power (by omega))⟩

theorem finish (h : Bound j f n) (hn : n ≤ 3000) : Ctrl2 j f G :=
  h.both.mono (G_ge _ (by omega))

theorem const {z : ℝ} (h : |z| ≤ 10^n) : Bound j (fun _ _ _ => z) n :=
  of_ctrl (Ctrl2.const h)

theorem ep : Bound j (fun b _ _ => Annular75.ep b) 0 :=
  of_ctrl (Ctrl2.ep.mono (tiny_small.trans (by norm_num)))

theorem w : Bound j (fun _ x _ => x) 0 := of_ctrl (Ctrl2.w.mono (by norm_num))
theorem u : Bound j (fun _ _ t => t) 0 := of_ctrl (Ctrl2.u.mono (by norm_num))

theorem congr (h : Bound j f n) (he : ∀ b x t, f b x t = g b x t) : Bound j g n := by
  have hh : f = g := funext fun b => funext fun x => funext fun t => he b x t
  rwa [← hh]

private lemma addm (hl : m < l) (hr : n < l) : (10:ℝ)^m + 10^n ≤ 10^l := by
  have hm := power (show m+1 ≤ l by omega)
  have hn := power (show n+1 ≤ l by omega)
  rw [pow_succ] at hm hn
  linarith only [hm,hn,pow_nonneg (show 0 ≤ (10:ℝ) by norm_num) l]

theorem add (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t + g b x t) (max m n + 1) :=
  ⟨(h.first.add g'.first).mono (addm (by omega) (by omega)),
    (h.both.add g'.both).mono (addm (by omega) (by omega))⟩

theorem sub (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t - g b x t) (max m n + 1) :=
  ⟨(h.first.sub g'.first).mono (addm (by omega) (by omega)),
    (h.both.sub g'.both).mono (addm (by omega) (by omega))⟩

private lemma mulm {a : ℝ} (ha : a ≤ 10) (ht : m+n < l) :
    a*10^m*10^n ≤ 10^l := by
  rw [mul_assoc,← pow_add]
  calc
    _ ≤ 10*(10:ℝ)^(m+n) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (10:ℝ)^(m+n+1) := (pow_succ' _ _).symm
    _ ≤ _ := power (by omega)

theorem mul (h : Bound j f m) (g' : Bound j g n) :
    Bound j (fun b x t => f b x t * g b x t) (m+n+1) :=
  ⟨(h.first.mul g'.first).mono (mulm (by norm_num) (by omega)),
    (h.both.mul g'.both).mono (mulm (by norm_num) (by omega))⟩

theorem sq (h : Bound j f n) : Bound j (fun b x t => (f b x t)^2) (n+n+1) := by
  simpa only [pow_two] using h.mul h

theorem inv_size (n l : ℕ) {k : ℝ} (hk : 0 < k) (hl : 16*(k+1)^3 ≤ 10^l) :
    4*(k+1)^3*((10:ℝ)^n+1)^2 ≤ 10^(2*n+l) := by
  have h : 1 ≤ (10:ℝ)^n := one_le_pow₀ (by norm_num)
  calc
    _ ≤ 4*(k+1)^3*(2*10^n)^2 := by gcongr; linarith only [h]
    _ = 16*(k+1)^3*((10:ℝ)^n)^2 := by ring
    _ ≤ (10:ℝ)^l*(10^n)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega

theorem inv (h : Bound j f n) (hl : ∀ b x t, tile j x t → 1 ≤ f b x t) :
    Bound j (fun b x t => (f b x t)⁻¹) (2*n+3) := by
  have hp (b x t) (ht : tile j x t) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hl b x t ht)
  have hg := (h.first.inv (k:=1) (by norm_num)
    (by simpa only [div_one] using hl)).mono (inv_size n 3 (by norm_num) (by norm_num))
  have h2 : 4*(10:ℝ)^(6*n)*(4*10^(2*n+3)*10^(2*n+3)) ≤ 10^(6*(2*n+3)) :=
    (mul_le_mul_of_nonneg_left (mulm (l:=4*n+7) (by norm_num) (by omega)) (by positivity)).trans
      (mulm (by norm_num) (by omega))
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.both.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  refine ⟨hg,fun b x t ht => (h.both.smooth b x t ht).inv (hp b x t ht).ne',
    hg.mono (power (by omega)),?_,?_⟩
  · apply ((h.both.ctrl1.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d1_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]
  · apply ((h.both.ctrl2.neg.mul (hg.mul hg)).mono h2).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hf hf'
    refine Eq.trans ?_ ((d2_has hf).inv hf'.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,pow_two,mul_inv_rev]

theorem div (h : Bound j f m) (w : Bound j g n) (hl : ∀ b x t, tile j x t → 1 ≤ g b x t) :
    Bound j (fun b x t => f b x t / g b x t) (m + (2*n+3) + 1) := by
  simpa only [div_eq_mul_inv] using h.mul (w.inv hl)

end Bound
end
end Annular75
