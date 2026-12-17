import Quartic77.Upper.Exterior.WholePeriod

/-! # Quantitative comparison arbitrarily close to the crest

If the kernel ratio at the matched level is small, a short interval
immediately left of the crest supplies a negative mass. Its length
and the lower bound on the kernel are proportional to the remaining
height difference. This gives a quadratic margin in that difference.
-/
namespace Peak77.Whole
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {h k x η : ℝ}

def D : ℝ := (1/10)^3000
theorem D_pos : 0 < D := pow_pos (by norm_num) _
theorem D_small (n : ℕ) (hn : n ≤ 3000) : D ≤ 1/10^n := by
  rw [←one_div_pow]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
theorem D_tiny : D ≤ 1/10^18 := D_small _ (by decide)
theorem D_le : D ≤ 1 := D_tiny.trans (by norm_num)
theorem D_Huge (n : ℕ) (hn : n ≤ 16) : 1/G < D^n := by
  unfold G D
  rw [←one_div_pow,←pow_mul]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

theorem D_power (hx : 1/10 ≤ x) (n : ℕ) (hn : n ≤ 2790) : D ≤ x^n / 10^6 := by
  have hi := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/10 by norm_num) hx n
  rw [one_div_pow] at hi
  calc
    _ ≤ (1:ℝ)/10^(n+6) := D_small _ (by omega)
    _ = (1/10^n)/10^6 := by rw [pow_add,div_div]
    _ ≤ _ := div_le_div_of_nonneg_right hi (by norm_num)

theorem B_le_one (hx : x ∈ Icc 0 A) : B x ≤ 1 := by
  unfold B
  have ht : x^2789 ≤ 1 := pow_le_one₀ hx.1 (hx.2.trans bounds.2.2.le)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr hx.2) ht).trans (by linarith only [hx.1,bounds.2.2])

private theorem rise (hx : x ∈ Icc 0 C) : B C - B x ≤ 2790*(C-x) := by
  have ht (t : ℝ) (ht : t ∈ Icc 0 C) : ‖deriv B t‖ ≤ 2790 := by
    rw [Real.norm_eq_abs,(B_der _).deriv,slope]
    have h := sub_nonneg.mpr ht.2
    have hp := pow_nonneg ht.1 2788
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp h))]
    have hu : t^2788 ≤ 1 := pow_le_one₀ ht.1 (ht.2.trans (CA.le.trans bounds.2.2.le))
    linarith only [mul_le_of_le_one_left h hu,ht.1,CA,bounds.2.2]
  have hv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (B_der x).differentiableAt) ht (convex_Icc _ _) hx ⟨Cpos.le,le_rfl⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.2)] at hv
  exact (le_abs_self _).trans hv

def patch (η : ℝ) := C-η/10^9

private theorem patch_pos (hu : η ≤ 1) : 1/10 < patch η := by
  unfold patch
  linarith only [bounds.1,hu]

private theorem patch_order (hp : 0 < η) : patch η < C := by
  unfold patch
  linarith only [hp]

private theorem kernel_min (hk : 0 < k) (hp : 0 < η) (hu : η ≤ 1) (ht : k+η ≤ B C)
    (hx : x ∈ Icc (patch η) C) : η/2 ≤ ker k (B x) := by
  have hs : x ∈ Icc 0 C := ⟨by linarith only [patch_pos hu,hx.1],hx.2⟩
  have hb : B x ≤ 1 := B_le_one ⟨hs.1,hx.2.trans CA.le⟩
  have hl : k + η/2 ≤ B x := by
    unfold patch at hx
    linarith only [rise hs,ht,hx.1,hp]
  have he : k ≤ B x := by linarith only [hl,hp]
  have hm : η/2 ≤ 1-k/B x := by
    have hn := (div_le_iff₀ (hk.trans_le he)).mpr
      (show k ≤ (1-η/2)*B x by linarith only [hl,mul_le_mul_of_nonneg_left hb hp.le])
    linarith only [hn]
  rw [ker,max_eq_right he]
  exact Real.le_sqrt_of_sq_le (by nlinarith only [hp,hu,hm])

private theorem Pair.patch_max (p : Pair) (hu : η ≤ 1) (hx : x ∈ Icc (patch η) C) :
    p.density x ≤ -(D/10^7) := by
  have hp : 1/10 ≤ x := (patch_pos hu).le.trans hx.1
  have hh : 0 ≤ x := by linarith only [hp]
  have he := iNear (x:=x) (by unfold patch at hx; linarith only [hx.1,hu]) hx.2
  have ha : 1/100 ≤ Real.sqrt (A-x) :=
    Real.le_sqrt_of_sq_le (by linarith only [bounds.2.1,hx.2])
  have hb := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (A-x))
  have hc := mul_nonneg (mul_nonneg p.positive.le hh) (sub_nonneg.mpr hx.2)
  have hd : p.adjusted x ≤ -(1/10^7) := by
    unfold Pair.adjusted coeff
    linarith only [hb,hc,ha]
  have hz := D_power hp 2787 (by decide)
  unfold Pair.density
  linarith only [mul_le_mul_of_nonneg_left hd (pow_nonneg hh 2787),hz,D_pos]

private theorem Pair.patch_gain (p : Pair) (hh : 0 < h) (hk : h < k)
    (hp : 0 < η) (hu : η ≤ 1) (ht : k+η ≤ B C) (hr : p.ratio h k ≤ η/4)
    (hx : x ∈ Icc (patch η) C) : D*η/10^8 ≤ p.gain h k x := by
  have hl : η/4 ≤ ker k (B x)-p.ratio h k*ker h (B x) := by
    linarith only [kernel_min (hh.trans hk) hp hu ht hx,
      mul_le_of_le_one_right (p.ratio_nn h k) (ker_le hh (B x)),hr]
  have he : D/10^7 ≤ -p.density x := by linarith only [p.patch_max hu hx]
  have hw := mul_le_mul he hl (by linarith only [hp]) (by linarith only [he,D_pos])
  unfold Pair.gain Pair.weighted
  linarith only [hw,mul_pos D_pos hp]

private theorem Pair.tight (p : Pair) (hh : 0 < h) (hk : h < k)
    (hp : 0 < η) (hu : η ≤ 1) (ht : k+η ≤ B C) (hr : p.ratio h k ≤ η/4) :
    D*η^2/10^17 ≤ p.ratio h k * period h-period k := by
  have hn : ∀ u v, IntervalIntegrable (p.gain h k) volume u v :=
    (p.gain_cont hh hk).intervalIntegrable
  have hz : 0 ≤ patch η := by linarith only [patch_pos hu]
  have hl := (patch_order hp).le
  have hi := intervalIntegral.integral_mono_on hl intervalIntegrable_const (hn _ _)
    (fun _ hx => p.patch_gain hh hk hp hu ht hr hx)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  have hu' := intervalIntegral.integral_nonneg (μ:=volume) hz
    (fun _ hx => p.gain_nn hh hk ⟨hx.1,hx.2.trans (hl.trans CA.le)⟩)
  have hv := intervalIntegral.integral_nonneg (μ:=volume) CA.le
    (fun _ hx => p.gain_nn hh hk ⟨Cpos.le.trans hx.1,hx.2⟩)
  rw [←p.gain_eq hh hk,←intervalIntegral.integral_add_adjacent_intervals (hn 0 C) (hn C A),
    ←intervalIntegral.integral_add_adjacent_intervals (hn 0 (patch η)) (hn (patch η) C)]
  rw [show C-patch η=η/10^9 by unfold patch; ring] at hi
  linarith only [hi,hu',hv]

theorem upper (hh : 0 < h) (hk : h ≤ k) (hn : period h ≤ -D^2)
    (hp : 0 < η) (hu : η ≤ 1) (ht : k+η ≤ B C) : period k ≤ -(η^2*D^3) := by
  have he : η^2*D^3 ≤ η/4*D^2 := by
    have ha : η*D ≤ 1/4 := (mul_le_of_le_one_left D_pos.le hu).trans (by linarith only [D_tiny])
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hp.le (sq_nonneg D))]
  rcases hk.eq_or_lt with rfl|hk
  · linarith only [hn,he,sq_nonneg D,mul_le_mul_of_nonneg_right hu (sq_nonneg D)]
  obtain ⟨p⟩ := pair_exists
  have hq := mul_le_mul_of_nonneg_left hn (p.ratio_nn h k)
  rcases le_total (η/4) (p.ratio h k) with ha|ha
  · linarith only [he,p.compare hh hk,hq,mul_le_mul_of_nonneg_right ha (sq_nonneg D)]
  · have hv := p.tight hh hk hp hu ht ha
    have hw : D^2 ≤ 1/10^17 := by
      linarith only [mul_le_mul_of_nonneg_right D_le D_pos.le,D_tiny]
    linarith only [hv,hq,mul_nonneg (p.ratio_nn h k) (sq_nonneg D),
      mul_le_mul_of_nonneg_right hw (mul_nonneg D_pos.le (sq_nonneg η))]

end
end Peak77.Whole
