import Quartic77.Upper.Full.Mesh
import Quartic77.Full.FOTwenty

/-! # Exact fixed-point count on the entire certified short band -/
namespace Full77.Upper
open Rescale Quartic77.Tangency Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

def small := Icc (1/10^39:ℝ) (1/10^32)

theorem covered {h : ℝ} (hh : h ∈ small) :
    ∃ x, 0 < x ∧ x^2 ∈ CertReal.dom ∧ h = label x := by
  have hw : 10^32*h ∈ CertReal.dom := by
    constructor <;> linarith only [hh.1,hh.2]
  have hp := CertReal.dom_pos hw
  refine ⟨Real.sqrt (10^32*h), Real.sqrt_pos.mpr hp, ?_, ?_⟩
  · rwa [Real.sq_sqrt hp.le]
  · rw [label, CertReal.H, scale_eq, Real.sq_sqrt hp.le]
    ring

theorem label_small {x : ℝ} (hx : x^2 ∈ CertReal.dom) : label x ∈ small := by
  rw [label,CertReal.H,scale_eq]
  constructor <;> linarith only [hx.1,hx.2]

theorem small_launch {h : ℝ} (hh : h ∈ small) : h ∈ Scalar.launch := by
  constructor <;> linarith only [hh.1,hh.2]

private theorem normalized_error {x : ℝ} (hp : 0 < x) (hw : x^2 ∈ CertReal.dom) :
    |normalized period x - ordinary weight x| ≤ 1/10^10 + 1/10^6*x^20 := by
  obtain ⟨T,k,h,hp',hv'⟩ := complete
  have he : CertReal.value T k = curve := by
    funext w
    simp only [CertReal.value,curve,bits,Int.cast_pow,Int.cast_ofNat,hp',hv']
  have hs := (h.correct hw).val
  rw [he,abs_sub_comm] at hs
  have ht := scaled_gap hs (by norm_num : |(1:ℝ)| ≤ 2)
  simp only [mul_one] at ht
  change |normalized period x - pull curve x| ≤ _ at ht
  rw [(curve_eq hp).self_of_nhds,model_eq] at ht
  have hh : |x| ≤ 1 := by rw [abs_of_pos hp]; nlinarith only [hw.2]
  have h1 := abs_le.mp (value_ok.error hh)
  have h2 := abs_le.mp ht
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,pow_nonneg hp.le 20]

/-- The scale is that of the actual displacement divided by sigma times epsilon. -/
theorem nominal_small {h : ℝ} (hl : 1/10^39 ≤ h) (hu : h ≤ label (1/25)) :
    1/10^330 < period h := by
  have h1 : h ∈ small := ⟨hl, hu.trans (by rw [label,CertReal.H,scale_eq];norm_num)⟩
  obtain ⟨x,hx,hw,rfl⟩ := covered h1
  have hr : x ≤ 1/25 := by
    rw [label,label,CertReal.H,CertReal.H,scale_eq] at hu
    nlinarith only [hu]
  have hp := below_first ⟨hx.le,hr⟩
  have ht := (abs_le.mp (normalized_error hx hw)).1
  have hv : 1/10^10 < normalized period x := by linarith only [hp,ht,pow_nonneg hx.le 20]
  unfold normalized at hv
  rw [lt_div_iff₀ size_pos,size,one_div_mul_one_div,←pow_add] at hv
  exact hv

theorem normalized_zero {x : ℝ} (hh : label x ∈ Scalar.launch)
    (hf : Scalar.ret D (label x) = label x) : normalized (Scalar.disp D F) x = 0 := by
  rw [normalized,disp_eq hh,hf,sub_self,zero_div,zero_div]

theorem fixed_window {h : ℝ} (hh : h ∈ small) (hf : Scalar.ret D h = h) :
    ∃ i : Fin 20, ∃ x ∈ Ioo (ordinaryWindow i).left (ordinaryWindow i).right, label x = h := by
  obtain ⟨x,hp,hw,rfl⟩ := covered hh
  have hv : x ∈ Icc (0:ℝ) 1 := ⟨hp.le,by nlinarith only [hw.2]⟩
  have hn := normalized_zero (small_launch hh) hf
  have hb : 1/G^40 ≤ 1/10^350 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact (G_ge 350 (by decide)).trans (by simpa only [pow_one] using G_mono (by decide : 1 ≤ 40))
  have ht := (Scalar.value_error D_bounds F_bounds (small_launch hh)).le.trans hb
  rw [nominal_eq (Scalar.launch_subset (small_launch hh))] at ht
  have hy := scaled_gap ht (by norm_num : |(1:ℝ)| ≤ 2)
  simp only [mul_one] at hy
  change |normalized (Scalar.disp D F) x - normalized period x| ≤ _ at hy
  rw [hn,zero_sub,abs_neg] at hy
  have he := normalized_error hp hw
  have hout : ¬outside x := by
    intro ho
    have hmodel := Upper.model_gap hv ho
    rw [abs_sub_comm] at he
    linarith only [hmodel,he,hy,pow_nonneg hp.le 20,
      abs_sub_abs_le_abs_sub (ordinary weight x) (normalized period x)]
  unfold outside at hout
  push Not at hout
  obtain ⟨i,hi⟩ := hout
  exact ⟨i,x,hi,rfl⟩

private theorem pull_fixed {i : Fin 20} {h : ℝ} (hf : Fixed i h) :
    ∃ x ∈ Icc (ordinaryWindow i).left (ordinaryWindow i).right, label x = h := by
  have wd := (ordinary_tests i weight_lower).width
  exact intermediate_value_Icc wd.le
    (fun x _ => (label_has x).continuousAt.continuousWithinAt)
    ⟨hf.window.1.le,hf.window.2.le⟩

theorem fixed_unique {i : Fin 20} {h x : ℝ} (hf : Fixed i h)
    (hx : x ∈ Icc (ordinaryWindow i).left (ordinaryWindow i).right)
    (hr : Scalar.ret D (label x) = label x) : label x = h := by
  obtain ⟨y,hy,he⟩ := pull_fixed hf
  obtain ⟨z,hz⟩ := (ordinary_tests i weight_lower).transfer (rescale_control.close period_checked i)
  have h1 := hz.unique x hx (normalized_zero (label_mem (range_window i hx)) hr)
  have h2 := hz.unique y hy (normalized_zero (label_mem (range_window i hy)) (he ▸ hf.fixed))
  exact (congrArg label (h1.trans h2.symm)).trans he

theorem fixed_small {i : Fin 20} {h : ℝ} (hf : Fixed i h) : h ∈ small := by
  obtain ⟨x,hx,rfl⟩ := pull_fixed hf
  exact label_small (w_dom (range_window i hx))

def shortFixed : Set ℝ := {h | h ∈ small ∧ Scalar.ret D h = h}

theorem fixed_set {q : Fin 20 → ℝ} (hq : ∀ i, Fixed i (q i)) : shortFixed = range q := by
  ext h
  constructor
  · rintro ⟨hh,hf⟩
    obtain ⟨i,x,hx,rfl⟩ := fixed_window hh hf
    exact ⟨i,(fixed_unique (hq i) (Ioo_subset_Icc_self hx) hf).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨fixed_small (hq i),(hq i).fixed⟩

theorem short_count : shortFixed.encard = 20 := by
  obtain ⟨q,hq,hm⟩ := rescale_control.fixed_points period_checked
  rw [fixed_set hm]
  rw [←image_univ,hq.injective.encard_image,encard_univ]
  simp

end
end Full77.Upper
