import Quartic75.Exterior.EACtrlBound

/-! # A square-root estimate independent of the smallest annular height -/
namespace Annular75.Bound
open Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN} {n : ℕ}

private lemma sqrt_lower {x : ℝ} (hx : 1/100 ≤ x) : 1/10 ≤ Real.sqrt x :=
  le_trans (by norm_num) (Real.sqrt_le_sqrt hx)

private lemma sqrt_val (h : Val j f (10^n)) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Val j (fun b x t => Real.sqrt (f b x t)) (10^(n+1)) := by
  have hp : 1 ≤ (10:ℝ)^n := one_le_pow₀ (by norm_num)
  have hn (b x t) (ht : tile j x t) : 0 ≤ f b x t := (by linarith only [hl b x t ht])
  refine ⟨by positivity,?_,?_⟩
  · intro b x t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _),pow_succ]
    nlinarith only [hp,le_of_abs_le (h.size b x t ht),Real.sq_sqrt (hn b x t ht)]
  · intro b b' x y u v hx hu
    have hh := h.lip b b' x y u v hx hu
    have he : f b x y - f b' u v =
        (Real.sqrt (f b x y) - Real.sqrt (f b' u v))*(Real.sqrt (f b x y) + Real.sqrt (f b' u v)) :=
      by linarith only [Real.sq_sqrt (hn b x y hx),Real.sq_sqrt (hn b' u v hu)]
    have hs : 1/10 ≤ Real.sqrt (f b x y) + Real.sqrt (f b' u v) :=
      le_trans (sqrt_lower (hl b x y hx)) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    rw [he,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hs)] at hh
    rw [pow_succ]
    linarith only [hh,mul_le_mul_of_nonneg_left hs (abs_nonneg (Real.sqrt (f b x y)-Real.sqrt (f b' u v)))]

private lemma cost {a : ℝ} {m n l : ℕ} (ha : a ≤ 100) (ht : m+n+2 ≤ l) :
    a*10^m*10^n ≤ 10^l := by
  rw [mul_assoc,← pow_add]
  calc
    _ ≤ 100*(10:ℝ)^(m+n) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = (10:ℝ)^(m+n+2) := by rw [pow_add _ (m+n)]; ring
    _ ≤ _ := power ht

private lemma sqrt_first (h : Ctrl j f (10^n)) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Ctrl j (fun b x t => Real.sqrt (f b x t)) (10^(2*n+7)) := by
  have hp (b x t) (ht : tile j x t) : f b x t ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hl b x t ht))
  have hv := sqrt_val h.val hl
  have hc : (10:ℝ)+10^2*10^(n+1) ≤ 10^(n+5) := by
    rw [pow_add,pow_add]
    linarith only [show 1 ≤ (10:ℝ)^n from one_le_pow₀ (by norm_num)]
  have hg := (hv.inv (k:=10) (by norm_num) (fun b x t ht => sqrt_lower (hl b x t ht))).mono hc
  have hb : Val j (fun _ _ _ => (1:ℝ)/2) 1 := Val.const (by norm_num)
  have he : 2*(2*1*(10:ℝ)^n)*10^(n+5) ≤ 10^(2*n+7) := by
    rw [← mul_assoc 2]
    exact cost (by norm_num) (by omega)
  refine ⟨fun b x t ht => (h.smooth b x t ht).sqrt (hp b x t ht),hv.mono (power (by omega)),?_,?_⟩
  · apply (((hb.mul h.fst).mul hg).mono he).congr
    intro b x t ht
    refine Eq.trans ?_ ((h.deriv1 b ht).sqrt (hp b x t ht)).deriv.symm
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · apply (((hb.mul h.snd).mul hg).mono he).congr
    intro b x t ht
    refine Eq.trans ?_ ((h.deriv2 b ht).sqrt (hp b x t ht)).deriv.symm
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem sqrt (h : Bound j f n) (hl : ∀ b x t, tile j x t → 1/100 ≤ f b x t) :
    Bound j (fun b x t => Real.sqrt (f b x t)) (2*n+7) := by
  have hp (b x t) (ht : tile j x t) := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/100) (hl b x t ht)
  have hpos (b x t) (ht : tile j x t) : ∀ᶠ z in 𝓝 (x,t), 0 < f b z.1 z.2 :=
    (h.both.smooth b x t ht).continuousAt.eventually (lt_mem_nhds (hp b x t ht))
  have hf := sqrt_first h.first hl
  have hg := (hf.inv (k:=10) (by norm_num) (fun b x t ht => sqrt_lower (hl b x t ht))).mono
    (inv_size (2*n+7) 5 (by norm_num) (by norm_num))
  have hb : Ctrl j (fun _ _ _ => (1:ℝ)/2) 1 := Ctrl.const (by norm_num)
  have he : 4*(4*1*(10:ℝ)^(6*n))*10^(2*(2*n+7)+5) ≤ 10^(6*(2*n+7)) := by
    rw [← mul_assoc 4]
    exact cost (by norm_num) (by omega)
  refine ⟨hf,fun b x t ht => (h.both.smooth b x t ht).sqrt (hp b x t ht).ne',
    hf.mono (power (by omega)),?_,?_⟩
  · apply (((hb.mul h.both.ctrl1).mul hg).mono he).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hd hk
    refine Eq.trans ?_ ((d1_has hd).sqrt hk.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,mul_inv_rev]
    ring
  · apply (((hb.mul h.both.ctrl2).mul hg).mono he).congr
    intro b x t ht
    filter_upwards [h.both.nearby b ht,hpos b x t ht] with z hd hk
    refine Eq.trans ?_ ((d2_has hd).sqrt hk.ne').deriv.symm
    simp only [uncurry,div_eq_mul_inv,mul_inv_rev]
    ring

end
end Annular75.Bound
