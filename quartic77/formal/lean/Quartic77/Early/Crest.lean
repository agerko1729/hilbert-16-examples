import Quartic77.Early.Axis
import Mathlib.Analysis.Complex.ExponentialBounds

/- Adapted from Quartic75.Exterior PECrestBase, PECrestBound, PECrestJet, PECrestInt, PECrestMap, PECrestRate, PECrestTangent, PECrestEq, PECrest. -/


/-! # Factoring the square root at the upper turn -/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false

def band := Ioo (A-1/10^20) (A+1/10^20)
def box := Icc (904/1000:ℝ) (9048/10000)
def h (x : ℝ) := x-Ym
def z (x s : ℝ) := x-h x*s^2
def P (z : ℝ) := Real.exp (Chart.m*(Real.log z-Real.log A))
def G (z : ℝ) := P z*H₂ z/z^2
def E (x s : ℝ) := Real.exp (Chart.m*(Real.log x-Real.log (z x s)))
def D (x s : ℝ) := (E x s-1)/s^2
def rad (x s : ℝ) := q/delta*(h x+(x-A)*D x s)
def V (x s : ℝ) := Real.sqrt (rad x s)
def f (x s : ℝ) := 2*h x*s^2*G (z x s)*V x s
def J (x : ℝ) := ∫ s in (0:ℝ)..1, f x s

variable {x s : ℝ}

theorem A_band : A ∈ band := ⟨sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩

theorem Ym_bounds : 904/1000 < Ym ∧ Ym < 9046/10000 :=
  Locate.qr ⟨sub_le_self _ (by norm_num),le_rfl⟩

theorem x_bounds (hx : x ∈ band) : 90462/100000 < x ∧ x < 9048/10000 := by
  have hl := one_div_le_one_div_of_le (show (0:ℝ)<10491/1000 by norm_num) Peak77.q_bounds.1.le
  have hu := one_div_le_one_div_of_le Peak77.Coords.q_pos Peak77.q_bounds.2.le
  change 1-1/q-1/10^20 < x ∧ x < 1-1/q+1/10^20 at hx
  constructor <;> linarith only [hl,hu,hx.1,hx.2]

theorem x_mem (hx : x ∈ band) : x ∈ box :=
  ⟨(by linarith only [(x_bounds hx).1]),(x_bounds hx).2.le⟩

theorem h_bounds (hx : x ∈ band) : 1/10^5 ≤ h x ∧ h x ≤ 1 := by
  unfold h
  constructor <;> linarith only [(x_bounds hx).1,(x_bounds hx).2,Ym_bounds.1,Ym_bounds.2]

theorem h_pos (hx : x ∈ band) : 0 < h x := lt_of_lt_of_le (by norm_num) (h_bounds hx).1
theorem z_seg (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : z x s ∈ Icc Ym x := by
  have hp := mul_le_of_le_one_right (h_pos hx).le (pow_le_one₀ hs.1 hs.2 (n:=2))
  have hn := mul_nonneg (h_pos hx).le (sq_nonneg s)
  unfold z
  exact ⟨by linarith only [hp,show h x=x-Ym from rfl],sub_le_self _ hn⟩

theorem z_mem (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : z x s ∈ box :=
  ⟨Ym_bounds.1.le.trans (z_seg hx hs).1,(z_seg hx hs).2.trans (x_mem hx).2⟩

theorem box_pos (hx : x ∈ box) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem z_der (x s : ℝ) : HasDerivAt (fun y => z y s) (1-s^2) x := by
  apply ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).sub_const Ym).mul_const (s^2))).congr_deriv
  ring

theorem P_der (hx : 0 < x) : HasDerivAt P (P x*(Chart.m/x)) x :=
  (((Real.hasDerivAt_log hx.ne').sub_const (Real.log A)).const_mul Chart.m).exp

theorem D_der (hx : x ∈ band) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => D y s) (E x s*Chart.m*Ym/(x*z x s)) x := by
  have h1 := (box_pos (x_mem hx)).ne'
  have h2 := (box_pos (z_mem hx (Ioo_subset_Icc_self hs))).ne'
  have he := (((Real.hasDerivAt_log h1).sub ((z_der x s).log h2)).const_mul Chart.m).exp
  apply ((he.sub_const 1).div_const (s^2)).congr_deriv
  change E x s*(Chart.m*(x⁻¹-(1-s^2)/z x s))/s^2 = _
  field_simp [hs.1.ne']
  unfold z h
  ring

end
end Early77.Crest

/-! # Uniform bounds near the upper turn -/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false
local notation "m" => Chart.m
variable {x y s : ℝ}

private theorem log_diff (hx : x ∈ box) (hy : y ∈ box) :
    Real.log x-Real.log y ≤ (x-y)/y := by
  have hp := box_pos hx
  have hq := box_pos hy
  rw [← Real.log_div hp.ne' hq.ne',sub_div,div_self hq.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hp hq)

private theorem exp_bound (hx : x ∈ box) (hy : y ∈ box) :
    Real.exp (m*(Real.log x-Real.log y)) ≤ 30 := by
  have hh : (x-y)/y ≤ 1/1000 :=
    (div_le_iff₀ (box_pos hy)).mpr (by linarith only [hx.2,hy.1])
  have hg : m*(Real.log x-Real.log y) ≤ 3 :=
    (mul_le_mul_of_nonneg_left ((log_diff hx hy).trans hh) Chart.m_pos.le).trans
      (by linarith only [Chart.m_bounds.2])
  calc
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hg
    _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3).trans (by norm_num)

theorem P_pos (x : ℝ) : 0 < P x := Real.exp_pos _
theorem P_bound (hz : x ∈ box) : 1/30 ≤ P x ∧ P x ≤ 30 := by
  have hh := exp_bound (x_mem A_band) hz
  rw [show m*(Real.log A-Real.log x) = -(m*(Real.log x-Real.log A)) by ring,
    Real.exp_neg,← one_div] at hh
  change 1/P x ≤ 30 at hh
  exact ⟨by linarith only [(div_le_iff₀ (P_pos x)).mp hh],exp_bound hz (x_mem A_band)⟩

theorem E_pos (x s : ℝ) : 0 < E x s := Real.exp_pos _
theorem E_bound (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : |E x s| ≤ 30 := by
  rw [abs_of_pos (E_pos _ _)]
  exact exp_bound (x_mem hx) (z_mem hx hs)

theorem D_bound (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) : |D x s| ≤ 10^5 := by
  by_cases h0 : s = 0
  · simp [D,h0]
  have hz := z_mem hx hs
  have hp := box_pos hz
  have hq := E_pos x s
  have he : 1 ≤ E x s := Real.one_le_exp_iff.mpr
    (mul_nonneg Chart.m_pos.le (sub_nonneg.mpr (Real.log_le_log hp (z_seg hx hs).2)))
  have hu : (x-z x s)/z x s ≤ 1*s^2 := by
    rw [div_le_iff₀ hp,show x-z x s = h x*s^2 by unfold z; ring]
    linarith only [mul_le_mul_of_nonneg_right (show h x ≤ 1*z x s by
      unfold h; linarith only [(x_bounds hx).2,Ym_bounds.1,hz.1]) (sq_nonneg s)]
  have hd := Real.one_sub_inv_le_log_of_pos hq
  rw [show Real.log (E x s) = m*(Real.log x-Real.log (z x s)) from Real.log_exp _] at hd
  have hj : 1-(E x s)⁻¹ ≤ 3000*s^2 := calc
    _ ≤ _ := hd
    _ ≤ m*(1*s^2) := mul_le_mul_of_nonneg_left ((log_diff (x_mem hx) hz).trans hu) Chart.m_pos.le
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (show m ≤ 3000 by linarith only [Chart.m_bounds.2]) (sq_nonneg s)]
  have hw := mul_le_mul_of_nonneg_right hj hq.le
  rw [sub_mul,one_mul,inv_mul_cancel₀ hq.ne'] at hw
  unfold D
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (sq_nonneg s)),div_le_iff₀ (sq_pos_of_ne_zero h0)]
  linarith only [hw,sq_nonneg s,mul_le_mul_of_nonneg_right (le_of_abs_le (E_bound hx hs)) (sq_nonneg s)]

theorem ratio_bound : 1 ≤ q/delta ∧ q/delta ≤ 2 := by
  rw [le_div_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos,div_le_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos]
  constructor
  · change 1*(q-p) ≤ q
    linarith only [Peak77.p_bounds.1]
  · linarith only [Peak77.q_bounds.2,PK77.delta_range.1]

theorem rad_bounds (hx : x ∈ band) (hs : s ∈ Icc (0:ℝ) 1) :
    1/10^6 ≤ rad x s ∧ rad x s ≤ 4 := by
  have hv : |x-A| ≤ 1/10^20 := abs_le.mpr
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have he := abs_le.mp (Late77.ArcSize.prod hv (D_bound hx hs))
  have hl : 1/10^6 ≤ h x+(x-A)*D x s := by linarith only [he.1,(h_bounds hx).1]
  have hu : h x+(x-A)*D x s ≤ 2 := by linarith only [he.2,(h_bounds hx).2]
  have hp : 0 ≤ q/delta := by linarith only [ratio_bound.1]
  unfold rad
  exact ⟨by linarith only [mul_le_mul ratio_bound.1 hl (by norm_num) hp],
    by linarith only [mul_le_mul ratio_bound.2 hu (by linarith only [hl]) (by norm_num)]⟩

end
end Early77.Crest

/-! # Uniform derivatives at the upper turn in a fixed coordinate -/
namespace Early77.Crest
open Quartic77.Fixed Late77.ArcSize Filter Set Function
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {x s : ℝ}
local notation "I" => Ioo (0:ℝ) 1

private theorem box_abs (hx : x ∈ box) : |x| ≤ 1 := by
  rw [abs_of_pos (box_pos hx)]
  linarith only [hx.2]

private theorem box_inv (hx : x ∈ box) : |x⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (box_pos hx)),←one_div,div_le_iff₀ (box_pos hx)]
  linarith only [hx.1]

private theorem sq_abs (hs : s ∈ I) : |s^2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hs.1.le hs.2.le

private theorem slope_abs (hs : s ∈ I) : |1-s^2| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [sq_nonneg s,(abs_le.mp (sq_abs hs)).2]

private theorem zjet (hx : x ∈ band) (hs : s ∈ I) : Jet (fun y => z y s) x 1 1 0 :=
  ⟨box_abs (z_mem hx (Ioo_subset_Icc_self hs)),_,Step.const (slope_abs hs),
    Eventually.of_forall fun y => z_der y s⟩

private theorem linear {a : ℝ} (ha : |x-a| ≤ 1) : Jet (fun t => t-a) x 1 1 0 :=
  ⟨ha,_,Step.const (by norm_num : |(1:ℝ)| ≤ 1),Eventually.of_forall fun y =>
    (hasDerivAt_id' y).sub_const a⟩

private theorem hjet (hx : x ∈ band) : Jet h x 1 1 0 :=
  linear ((abs_of_pos (h_pos hx)).le.trans (h_bounds hx).2)

private theorem Gjet (hx : x ∈ band) (hs : s ∈ I) :
    Jet (fun y => G (z y s)) x (10^7) (10^12) (10^16) := by
  have hz := zjet hx hs
  have hm := z_mem hx (Ioo_subset_Icc_self hs)
  have hi := hz.inv (box_pos hm).ne' (box_inv hm)
  let g := fun y => Chart.m*(z y s)⁻¹*(1-s^2)
  let u := fun y => P (z y s)
  have hg : Step g x 6000 12000 :=
    ((hi.step.scale m_size).mul (Step.const (slope_abs hs))).mono (by norm_num) (by norm_num)
  have he : ∀ᶠ y in 𝓝 x, HasDerivAt u (u y*g y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    apply ((P_der (box_pos (z_mem hy (Ioo_subset_Icc_self hs)))).comp y (z_der y s)).congr_deriv
    unfold u g
    ring
  have hu : |u x| ≤ 30 := (abs_of_pos (P_pos _)).le.trans (P_bound hm).2
  have hu' : Step u x 30 180000 :=
    ⟨hu,_,(prod hu hg.val).trans (by norm_num),he.self_of_nhds⟩
  have hP : Jet u x 30 180000 (2*10^9) :=
    ⟨hu,_,(hu'.mul hg).mono (by norm_num) (by norm_num),he⟩
  have hH := ((Jet.const (prod m1 a3_size)).add (hz.scale (prod m_size a4_size))).add
    (hz.sq.scale (prod m2 a5_size))
  unfold G
  simp only [div_eq_mul_inv,←inv_pow]
  exact ((hP.mul hH).mul hi.sq).mono (by norm_num) (by norm_num) (by norm_num)

/-- Differentiating the quotient after cancelling the common s²
keeps the estimates uniform as s approaches zero. -/
private theorem Djet (hx : x ∈ band) (hs : s ∈ I) :
    Jet (fun y => D y s) x (10^5) (4*10^5) (10^10) := by
  let g := fun y => Chart.m*Ym*y⁻¹*(z y s)⁻¹
  have hm := z_mem hx (Ioo_subset_Icc_self hs)
  have hn := x_mem hx
  have hy : |Ym| ≤ 1 := abs_le.mpr ⟨by linarith only [Ym_bounds.1],by linarith only [Ym_bounds.2]⟩
  have hX : Step (fun y => y) x 1 1 := ⟨box_abs hn,1,by norm_num,hasDerivAt_id' x⟩
  have hi := hX.inv (box_pos hn).ne' (box_inv hn)
  have hj := (zjet hx hs).step.inv (box_pos hm).ne' (box_inv hm)
  have hg : Step g x 12000 48000 :=
    ((hi.scale (prod m_size hy)).mul hj).mono (by norm_num) (by norm_num)
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => D t s) (E y s*g y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    apply (D_der hy hs).congr_deriv
    simp only [g,div_eq_mul_inv,mul_inv_rev]
    ring
  have hu := E_bound hx (Ioo_subset_Icc_self hs)
  have hE : Step (fun y => E y s) x 30 (4*10^5) := by
    refine ⟨hu,_,(prod (prod hu hg.val) (sq_abs hs)).trans (by norm_num),?_⟩
    rw [show (fun y => E y s) = (fun y => D y s*s^2+1) by
      funext y; rw [D,div_mul_cancel₀ _ (pow_ne_zero _ hs.1.ne'),sub_add_cancel]]
    exact (hd.self_of_nhds.mul_const (s^2)).add_const 1
  exact ⟨D_bound hx (Ioo_subset_Icc_self hs),_,(hE.mul hg).mono (by norm_num) (by norm_num),hd⟩

private theorem Vjet (hx : x ∈ band) (hs : s ∈ I) :
    Jet (fun y => V y s) x 2 (10^10) (10^24) := by
  have hh : |x-A| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hq : |q/delta| ≤ 2 := abs_le.mpr ⟨by linarith only [ratio_bound.1],ratio_bound.2⟩
  have hr : Jet (fun y => rad y s) x (10^6) (2*10^6) (10^11) :=
    (((hjet hx).add ((linear hh).mul (Djet hx hs))).scale hq).mono
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g,hg,hd⟩ := hr.der
  have hm := rad_bounds hx (Ioo_subset_Icc_self hs)
  have hp : 0 < rad x s := lt_of_lt_of_le (by norm_num) hm.1
  have hn : 0 < V x s := Real.sqrt_pos.mpr hp
  have hv : (V x s)^2 = rad x s := Real.sq_sqrt hp.le
  have hl : 1/1000 ≤ V x s := by nlinarith only [hm.1,hn,hv]
  have hu : |V x s| ≤ 2 := by rw [abs_of_pos hn]; nlinarith only [hm.2,hv]
  have hi : |(V x s)⁻¹| ≤ 1000 := by
    rw [abs_of_pos (inv_pos.mpr hn),←one_div,div_le_iff₀ hn]
    linarith only [hl]
  have he : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => V t s) (1/2*g y*(V y s)⁻¹) y := by
    filter_upwards [hd,hd.self_of_nhds.continuousAt.eventually_ne hp.ne'] with y hy hz
    apply (hy.sqrt hz).congr_deriv
    simp only [V,div_eq_mul_inv,mul_inv_rev]
    ring
  have hb := hg.scale (by norm_num : |(1/2:ℝ)| ≤ 1)
  have hr' : Step (fun y => V y s) x 2 (10^10) :=
    ⟨hu,_,(prod hb.val hi).trans (by norm_num),he.self_of_nhds⟩
  exact ⟨hu,_,(hb.mul (hr'.inv hn.ne' hi)).mono (by norm_num) (by norm_num),he⟩

theorem jet (hx : x ∈ band) (hs : s ∈ I) : Jet (fun y => f y s) x (10^40) (10^40) (10^40) := by
  have ht := ((hjet hx).scale (by norm_num : |(2:ℝ)| ≤ 2)).mul (Jet.const (sq_abs hs))
  exact ((ht.mul (Gjet hx hs)).mul (Vjet hx hs)).mono (by norm_num) (by norm_num) (by norm_num)

theorem smooth (hx : x ∈ band) (hs : s ∈ I) : ContDiffAt ℝ 2 (uncurry f) (x,s) := by
  have hx' := (box_pos (x_mem hx)).ne'
  have hz := (box_pos (z_mem hx (Ioo_subset_Icc_self hs))).ne'
  have hR : rad x s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (rad_bounds hx (Ioo_subset_Icc_self hs)).1)
  have hu : ContDiffAt ℝ 2 (uncurry z) (x,s) := by unfold uncurry z h; fun_prop
  have hE : ContDiffAt ℝ 2 (uncurry E) (x,s) :=
    (contDiffAt_const.mul ((contDiffAt_fst.log hx').sub (hu.log hz))).exp
  have hD : ContDiffAt ℝ 2 (uncurry D) (x,s) :=
    (hE.sub contDiffAt_const).div (contDiffAt_snd.pow 2) (pow_ne_zero _ hs.1.ne')
  have hV : ContDiffAt ℝ 2 (uncurry V) (x,s) :=
    (contDiffAt_const.mul ((contDiffAt_fst.sub contDiffAt_const).add
      ((contDiffAt_fst.sub contDiffAt_const).mul hD))).sqrt hR
  have hP : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => P (z p.1 p.2)) (x,s) :=
    (contDiffAt_const.mul ((hu.log hz).sub contDiffAt_const)).exp
  have hH : ContDiff ℝ 2 H₂ := by unfold H₂ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
  have hG : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => G (z p.1 p.2)) (x,s) :=
    (hP.mul (hH.contDiffAt.comp (x,s) hu)).div (hu.pow 2) (pow_ne_zero _ hz)
  exact ((((contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_const)).mul
    (contDiffAt_snd.pow 2)).mul hG).mul hV)

end
end Early77.Crest

/-! # Differentiating the regularized crest on the open unit interval -/
namespace Early77.Crest
open Function Filter Set MeasureTheory
open PK77.Arc (fixed fixed_bound)
open Cap77 (d1)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "I" => Ioo (0:ℝ) 1

section
variable {l s : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}

private lemma open_integral (f : ℝ → ℝ → ℝ) :
    fixed f = fun x => ∫ s in I, f x s := by
  funext x
  rw [fixed,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

private lemma measurable (h : ∀ s ∈ I, ContinuousAt (uncurry f) (l,s)) :
    AEStronglyMeasurable (f l) (volume.restrict I) := by
  have hc : ContinuousOn (f l) I := by
    intro s hs
    exact ((h s hs).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  exact hc.aestronglyMeasurable measurableSet_Ioo

private lemma partial_cont (h : ContDiffAt ℝ 1 (uncurry f) (l,s)) :
    ContinuousAt (uncurry (d1 f)) (l,s) := by
  have hd : ContinuousAt (fun p => fderiv ℝ (uncurry f) p (1,0)) (l,s) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with p hp
  exact Cap77.d1_eq hp.differentiableAt_one

private theorem fixed_der (ht : l ∈ band)
    (hf : ∀ x, x ∈ band → ∀ s ∈ I, ContDiffAt ℝ 1 (uncurry f) (x,s))
    (h0 : ∀ s ∈ I, |f l s| ≤ C)
    (h1 : ∀ x, x ∈ band → ∀ s ∈ I, |d1 f x s| ≤ C) :
    HasDerivAt (fixed f) (fixed (d1 f) l) l := by
  have he : ∀ᶠ x in 𝓝 l, x ∈ band := isOpen_Ioo.mem_nhds ht
  have hm x (h : x ∈ band) := measurable (fun s hs => (hf x h s hs).continuousAt)
  have hm' := measurable (fun s hs => partial_cont (hf l ht s hs))
  have ha : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict I) := integrableOn_const (by simp)
  have hi := hc.mono' (hm l ht) (ha.mono (fun s hs => h0 s hs))
  have hb : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ band, ‖d1 f x s‖ ≤ C :=
    ha.mono fun s hs x hx => h1 x hx s hs
  have hd : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ band,
      HasDerivAt (fun z => f z s) (d1 f x s) x :=
    ha.mono fun s hs x hx => Cap77.d1_has (hf x hx s hs).differentiableAt_one
  rw [open_integral,open_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:=band) he (he.mono hm) hi hm' hb hc hd).2

end

variable {x : ℝ}

theorem der (hx : x ∈ band) : HasDerivAt J (∫ s in (0:ℝ)..1, d1 f x s) x :=
  fixed_der hx (fun _ h _ hs => (smooth h hs).of_le (by norm_num))
    (fun _ hs => (jet hx hs).val) (fun _ h _ hs => (jet h hs).step.first)

theorem der2_has (hx : x ∈ band) :
    HasDerivAt (deriv J) (fixed (d1 (d1 f)) x) x := by
  have he : deriv J =ᶠ[𝓝 x] fixed (d1 f) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (der hy).deriv
  exact (fixed_der hx (fun _ h _ hs => Cap77.d1_smooth (smooth h hs))
    (fun _ hs => (jet hx hs).step.first) (fun _ h _ hs => (jet h hs).second)).congr_of_eventuallyEq he

theorem der2 (hx : x ∈ band) : DifferentiableAt ℝ (deriv J) x :=
  (der2_has hx).differentiableAt

theorem der_bound (hx : x ∈ band) : |deriv J x| ≤ 10^40 := by
  rw [(der hx).deriv]
  exact fixed_bound (f:=d1 f) (fun _ hs => (jet hx hs).step.first)

theorem der2_bound (hx : x ∈ band) : |deriv (deriv J) x| ≤ 10^40 := by
  rw [(der2_has hx).deriv]
  exact fixed_bound (fun _ hs => (jet hx hs).second)

end
end Early77.Crest

/-! # Identifying the scaled integrals at the two nearby heights -/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false
local notation "m" => Chart.m
local notation "I" => Icc (0:ℝ) 1
variable {F x s : ℝ}

theorem b_band (ht : Good F) : b F ∈ band :=
  ⟨by linarith only [ht.crest.1],by linarith only [ht.crest.2]⟩

theorem z_zero (x : ℝ) : z x 0 = x := by unfold z; ring
theorem z_one (x : ℝ) : z x 1 = Ym := by unfold z h; ring
theorem z_der_s (x s : ℝ) : HasDerivAt (z x) (-2*h x*s) s := by
  apply ((((hasDerivAt_id' s).pow 2).const_mul (h x)).const_sub x).congr_deriv
  norm_num
  ring

theorem D_id (x s : ℝ) : s^2*D x s = E x s-1 := by
  by_cases hz : s = 0
  · simp [hz,E,z_zero]
  · exact mul_div_cancel₀ _ (pow_ne_zero _ hz)

theorem P_mix (F x : ℝ) : kAt F x*P x = weight F/A^m := by
  unfold kAt P weight
  rw [Real.rpow_def_of_pos EllipseRef77.A_pos,← Real.exp_add,← Real.exp_sub]
  congr 1
  ring

theorem K_mix (F x s : ℝ) : kAt F x*E x s = kAt F (z x s) := by
  unfold kAt E
  rw [← Real.exp_add]
  congr 1
  ring

theorem gap (x : ℝ) : q*(1-x)-1 = q*(A-x) := Locate.gap_eq _

theorem rad_eq (x s : ℝ) : s^2*rad x s = (q*(1-z x s)-1-q*(A-x)*E x s)/delta := by
  rw [gap,rad,show E x s = 1+s^2*D x s by linarith only [D_id x s]]
  unfold z
  ring

theorem U_mix (ht : Good F) (hs : s ∈ I) :
    uAbs F (z (b F) s) = s*V (b F) s := by
  unfold uAbs
  rw [← K_mix,← ht.turns.hi,gap (b F),← rad_eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.1]
  rfl

theorem ue_mix (hs : s ∈ I) : ue (z A s) = s*V A s := by
  have he := rad_eq A s
  simp only [sub_self,mul_zero,zero_mul,sub_zero] at he
  unfold ue
  rw [← he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.1]
  rfl

theorem f_turn (ht : Good F) (hs : s ∈ I) :
    f (b F) s = weight F/A^m*(uD F (z (b F) s)*(2*h (b F)*s)) := by
  have hk := (Peak77.Nominal.kAt_pos F (z (b F) s)).ne'
  rw [← P_mix F (z (b F) s),uD,U_mix ht hs,f,G]
  field_simp

theorem f_ellipse (hs : s ∈ I) :
    f A s = 1/A^m*(eU (z A s)*(2*h A*s)) := by
  have hz := box_pos (z_mem A_band hs)
  have he : P (z A s) = (z A s)^m/A^m := by
    unfold P
    rw [Real.rpow_def_of_pos hz,Real.rpow_def_of_pos EllipseRef77.A_pos,← Real.exp_sub]
    congr 1
    ring
  rw [f,G,he,eU,Real.rpow_sub hz,Real.rpow_two,ue_mix hs]
  ring

private theorem pull (hx : x ∈ band) {c : ℝ} {g : ℝ → ℝ}
    (hg : ∀ s, 0 < s → ContinuousAt g s)
    (hf : ∀ s ∈ I, f x s = c*(g (z x s)*(2*h x*s))) :
    J x = c*(∫ y in Ym..x, g y) := by
  have hc : ContinuousOn g (z x '' uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨s,hs,rfl⟩
    exact (hg _ (box_pos (z_mem hx hs))).continuousWithinAt
  have he := intervalIntegral.integral_comp_mul_deriv' (fun s _ => z_der_s x s)
    (show ContinuousOn (fun s => -2*h x*s) (uIcc (0:ℝ) 1) by fun_prop) hc
  simp only [z_zero,z_one,Function.comp_apply] at he
  unfold J
  rw [intervalIntegral.integral_symm x Ym,← he,← neg_mul_eq_mul_neg,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  rw [hf s hs]
  ring

theorem J_turn (ht : Good F) :
    J (b F) = (weight F/A^m) * (∫ y in Ym..b F, uD F y) :=
  pull (b_band ht) (fun _ h => Peak77.Nominal.uD_cont F h) (fun _ hs => f_turn ht hs)

theorem J_ellipse : J A = (1/A^m)*(∫ y in Ym..A, eU y) :=
  pull A_band (fun _ _ => eU_cont.continuousAt) (fun _ hs => f_ellipse hs)

def diff (x : ℝ) := (J x-J A)/(x-A)
def reduced (x : ℝ) := -2/q * (diff x / P x)

theorem eq_reduced (ht : Good F) : crest F = reduced (b F) := by
  have hp := P_mix F (b F)
  rw [← ht.turns.hi,gap] at hp
  have hn := (Real.rpow_pos_of_pos EllipseRef77.A_pos m).ne'
  have he : weight F = q*(A-b F)*P (b F)*A^m := ((eq_div_iff hn).mp hp).symm
  unfold crest reduced diff
  rw [J_turn ht,J_ellipse,he]
  field_simp [(Peak77.Coords.q_pos).ne',(P_pos (b F)).ne',
    (sub_pos.mpr ht.crest.2).ne',(sub_neg.mpr ht.crest.2).ne]
  ring

end
end Early77.Crest

/-! # Error and derivative of the secant near the ellipse -/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
set_option autoImplicit false
variable {x : ℝ}

private theorem step_der (hx : x ∈ band) : Step (deriv J) x (10^40) (10^40) :=
  ⟨der_bound hx,_,der2_bound hx,(der2 hx).hasDerivAt⟩

private theorem seg (hx : x ∈ band) {y : ℝ} (hy : y ∈ Icc x A) : y ∈ band :=
  ⟨hx.1.trans_le hy.1,hy.2.trans_lt A_band.2⟩

private theorem slope (hx : x ∈ band) (hn : x < A) :
    ∃ y ∈ Icc x A, deriv J y = diff x := by
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope J hn
    (fun _ h => (der (seg hx h)).continuousAt.continuousWithinAt)
    (fun _ h => (der (seg hx (Ioo_subset_Icc_self h))).differentiableAt.differentiableWithinAt)
  refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
  rw [he,diff,show x-A = -(A-x) by ring,show J x-J A = -(J A-J x) by ring,neg_div_neg_eq]

theorem diff_error (hx : x ∈ band) (hn : x < A) {v : ℝ} (hv : v ∈ Icc x A) :
    |diff x-deriv J v| ≤ 10^40*(A-x) := by
  obtain ⟨y,hy,he⟩ := slope hx hn
  rw [← he]
  have hh := Step.dist (convex_Icc _ _) (fun _ h => step_der (seg hx h)) hy hv
  have hey : |y-v| ≤ A-x := abs_le.mpr
    ⟨by linarith only [hy.1,hv.2],by linarith only [hy.2,hv.1]⟩
  exact hh.trans (mul_le_mul_of_nonneg_left hey (by norm_num))

private theorem diff_step (hx : x ∈ band) (hn : x < A) : Step diff x (10^40) (10^40) := by
  obtain ⟨y,hy,he⟩ := slope hx hn
  have hd : HasDerivAt diff ((deriv J x-diff x)/(x-A)) x := by
    have hj := (der hx).differentiableAt.hasDerivAt
    apply ((hj.sub_const (J A)).div ((hasDerivAt_id' x).sub_const A)
      (sub_neg.mpr hn).ne).congr_deriv
    unfold diff
    field_simp [(sub_neg.mpr hn).ne]
  refine ⟨he ▸ der_bound (seg hx hy),_,?_,hd⟩
  rw [abs_div,abs_of_neg (sub_neg.mpr hn),neg_sub,abs_sub_comm,
    div_le_iff₀ (sub_pos.mpr hn)]
  exact diff_error hx hn ⟨le_rfl,hn.le⟩

private theorem P_step (hx : x ∈ band) : Step P x 30 (10^5) := by
  have hg := P_bound (x_mem hx)
  have hp : |P x| ≤ 30 := by rw [abs_of_pos (P_pos x)]; exact hg.2
  have hx' := box_pos (x_mem hx)
  have hm : |Chart.m/x| ≤ 3200 := by
    rw [abs_of_pos (div_pos Chart.m_pos hx'),div_le_iff₀ hx']
    linarith only [(x_mem hx).1,Chart.m_bounds.2]
  exact ⟨hp,_,(prod hp hm).trans (by norm_num),P_der hx'⟩

private theorem inv_P (hx : x ∈ band) : |(P x)⁻¹| ≤ 30 := by
  rw [abs_of_pos (inv_pos.mpr (P_pos x)),← one_div,div_le_iff₀ (P_pos x)]
  linarith only [(P_bound (x_mem hx)).1]

private theorem coeff : |-2/q| ≤ 1 := by
  rw [abs_div,abs_of_pos Peak77.Coords.q_pos,div_le_iff₀ Peak77.Coords.q_pos]
  norm_num
  linarith only [Peak77.q_bounds.1]

theorem err (hx : x ∈ band) (hn : x < A) :
    |reduced x - (-2/q * deriv J A)| ≤ 10^50*(A-x) := by
  have he := diff_error hx hn ⟨hn.le,le_rfl⟩
  have hf := Step.dist (convex_Ioo _ _) (fun _ h => P_step h) hx A_band
  rw [show P A = 1 by simp [P],abs_of_neg (sub_neg.mpr hn),neg_sub] at hf
  have hg := prod (prod coeff (minus he (prod (der_bound A_band) hf))) (inv_P hx)
  rw [show reduced x - (-2/q * deriv J A) =
    -2/q*((diff x-deriv J A)-deriv J A*(P x-1))*(P x)⁻¹ by
      unfold reduced
      field_simp [(P_pos x).ne']
      ring]
  exact hg.trans (by linarith only [hn])

theorem rate (hx : x ∈ band) (hn : x < A) :
    DifferentiableAt ℝ reduced x ∧ |deriv reduced x| ≤ 10^80 := by
  have he := ((diff_step hx hn).mul ((P_step hx).inv (P_pos x).ne' (inv_P hx))).scale coeff
  exact ⟨he.d_at,he.first.trans (by norm_num)⟩

end
end Early77.Crest

/-!
# Differentiation at the reference ellipse

Variation of the coordinate z along the panel contributes
an exact derivative in the panel coordinate. Its boundary values
vanish, leaving an ordinary rational integrand.
-/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false
variable {s : ℝ}

def v := -wallU (epX false)
def exactTerm (s : ℝ) := (1-s^2)*s*G (z A s)*v
def target (s : ℝ) := v*H₂ (z A s)/(z A s)^2

theorem vp : 0 < v := neg_pos.mpr (Ellipse.x_left true)
theorem z_ref (s : ℝ) : z A s = EllipseRef77.zu (v*s) := by
  unfold z h Ym Q
  rw [(EllipseRef77.epX_Q false).1]
  unfold EllipseRef77.zu v
  ring

theorem V_ref (s : ℝ) : V A s = v := by
  have h := ue_mix (s:=1) (by norm_num)
  rw [z_ref,mul_one,Ellipse.ue_zu,abs_of_pos vp,one_mul] at h
  rw [h]
  simp only [V,rad,sub_self,zero_mul,add_zero]

theorem v_sq : v^2 = q/delta*h A := by
  rw [← V_ref 0,V,Real.sq_sqrt (le_trans (by norm_num) (rad_bounds A_band (by norm_num)).1)]
  simp only [rad,sub_self,zero_mul,add_zero]

theorem V_der (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => V x s) ((1+D A s)*v/(2*h A)) A := by
  have hd := (hasDerivAt_id' A).sub_const Ym
  have hr := (hd.add (((hasDerivAt_id' A).sub_const A).mul (D_der A_band hs))).const_mul (q/delta)
  have hn : rad A s ≠ 0 := by linarith only [(rad_bounds A_band (Ioo_subset_Icc_self hs)).1]
  apply (hr.sqrt hn).congr_deriv
  change (q/delta)*(1+(1*D A s+(A-A)*_))/(2*V A s) = _
  rw [V_ref,sub_self,zero_mul,add_zero,show q/delta = v^2/h A from
    (eq_div_iff (h_pos A_band).ne').mpr v_sq.symm]
  field_simp [vp.ne',(h_pos A_band).ne']

theorem G_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 G x := by
  unfold G P H₂ Quartic77.Fixed.Dyadic.ChordForm.H
  fun_prop (disch := positivity)

theorem exact_smooth (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 exactTerm s := by
  have he : ContDiffAt ℝ 1 (fun t => G (z A t)) s :=
    (G_smooth (box_pos (z_mem A_band hs))).comp s (by unfold z; fun_prop)
  unfold exactTerm
  fun_prop

theorem at_ref (hs : s ∈ Ioo (0:ℝ) 1) :
    Cap77.d1 f A s + deriv exactTerm s = target s := by
  have hz := box_pos (z_mem A_band (Ioo_subset_Icc_self hs))
  have hG := (G_smooth hz).differentiableAt_one.hasDerivAt
  have h1 := hG.comp A (z_der A s)
  have h2 := hG.comp s (z_der_s A s)
  have h3 := ((((hasDerivAt_id' A).sub_const Ym).const_mul 2).mul_const (s^2)).mul h1
  have h4 := h3.mul (V_der hs)
  have h5 := (((((hasDerivAt_id' s).pow 2).const_sub 1).mul (hasDerivAt_id' s)).mul h2).mul_const v
  have he : Cap77.d1 f A s =
      (2*s^2*G (z A s) + 2*h A*s^2*(deriv G (z A s)*(1-s^2)))*v +
        2*h A*s^2*G (z A s)*((1+D A s)*v/(2*h A)) := by
    refine h4.deriv.trans ?_
    simp only [Pi.mul_apply,Function.comp_apply,V_ref,mul_one,h]
  have hf : deriv exactTerm s =
      ((1-3*s^2)*G (z A s)+(1-s^2)*s*(deriv G (z A s)*(-2*h A*s)))*v := by
    refine h5.deriv.trans ?_
    simp only [Pi.mul_apply,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat]
    ring
  rw [he,hf]
  have hid : P (z A s)*E A s = 1 := by
    rw [P,E,← Real.exp_add,show Chart.m*(Real.log (z A s)-Real.log A)+
      Chart.m*(Real.log A-Real.log (z A s)) = 0 by ring,Real.exp_zero]
  calc
    _ = v*(1+s^2*D A s)*G (z A s) := by field_simp [(h_pos A_band).ne']; ring
    _ = v*(P (z A s)*E A s)*H₂ (z A s)/(z A s)^2 := by rw [D_id,G]; ring
    _ = _ := by rw [hid,mul_one]; rfl

end
end Early77.Crest

/-! # The derivative at the ellipse equals the rational integral -/
namespace Early77.Crest
noncomputable section
open Quartic77.Fixed Set MeasureTheory
set_option autoImplicit false

private theorem target_cont {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContinuousAt target s := by
  have hz := box_pos (z_mem A_band hs)
  have hh : ContinuousAt (z A) s := (z_der_s _ _).continuousAt
  unfold target H₂ Quartic77.Fixed.Dyadic.ChordForm.H
  fun_prop (disch := positivity)

theorem deriv_eq : deriv J A = ∫ s in (0:ℝ)..1, target s := by
  have hu (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) := exact_smooth (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hs)
  have hd : IntervalIntegrable (deriv exactTerm) volume 0 1 :=
    ContinuousOn.intervalIntegrable fun s hs =>
      ((hu s hs).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt
  have hg : IntervalIntegrable target volume 0 1 :=
    ContinuousOn.intervalIntegrable fun s hs =>
      (target_cont (uIcc_of_le (show (0:ℝ) ≤ 1 from zero_le_one) ▸ hs)).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs =>
    (hu s hs).differentiableAt_one.hasDerivAt) hd
  simp only [exactTerm,one_pow,sub_self,zero_mul,mul_zero] at he
  rw [(der A_band).deriv]
  calc
    _ = ∫ s in (0:ℝ)..1, target s-deriv exactTerm s := by
      simp only [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo (fun _ hs => eq_sub_of_add_eq (at_ref hs))
    _ = _ := by rw [intervalIntegral.integral_sub hg hd,he,sub_zero]

theorem top_eq : top = -2/q * deriv J A := by
  let g := fun u => H₂ (EllipseRef77.zu u)/(q*(EllipseRef77.zu u)^2)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) g v
  simp only [smul_eq_mul,mul_zero,mul_one] at hs
  change -2*(∫ u in (0:ℝ)..v, g u) = _
  rw [← hs,deriv_eq,← mul_assoc,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [target,g,z_ref,div_eq_mul_inv,mul_inv_rev]
  ring

end
end Early77.Crest

/-! # Replacing the upper turn correction by its ellipse integral -/
namespace Early77
noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
variable {F : ℝ}

theorem Good.crest_error (ht : Good F) : |Early77.crest F-top| ≤ 1/10^50 := by
  rw [Crest.eq_reduced ht,Crest.top_eq]
  exact (Crest.err (Crest.b_band ht) ht.crest.2).trans (by linarith only [ht.crest.1])

theorem Good.crest_has (ht : Good F) :
    HasDerivAt Early77.crest (deriv Crest.reduced (b F)*deriv b F) F := by
  have hg := (Crest.rate (Crest.b_band ht) ht.crest.2).1.hasDerivAt
  have hd := hg.comp F ht.b_der.differentiableAt.hasDerivAt
  exact hd.congr_of_eventuallyEq (ht.eventually.mono (fun _ ht => Crest.eq_reduced ht))

theorem Good.crest_der (ht : Good F) : DifferentiableAt ℝ Early77.crest F :=
  ht.crest_has.differentiableAt

theorem Good.crest_slope (ht : Good F) : |deriv Early77.crest F| ≤ 1/10^8 := by
  rw [ht.crest_has.deriv]
  exact (Late77.ArcSize.prod (Crest.rate (Crest.b_band ht) ht.crest.2).2 ht.b_bound).trans
    (by norm_num)

end
end Early77
