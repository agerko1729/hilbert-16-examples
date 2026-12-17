import Quartic75.Exterior.PECrestBound
import Quartic75.Late.LLArcJet

/-! # Uniform derivatives at the upper turn in a fixed coordinate -/
namespace PeakEarly.Crest
open Quartic75 LateChord.ArcSize Filter Set Function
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
    Jet (fun y => G (z y s)) x (10^7) (10^11) (10^15) := by
  have hz := zjet hx hs
  have hm := z_mem hx (Ioo_subset_Icc_self hs)
  have hi := hz.inv (box_pos hm).ne' (box_inv hm)
  let g := fun y => Chart.m*(z y s)⁻¹*(1-s^2)
  let u := fun y => P (z y s)
  have hg : Step g x 2000 4000 :=
    ((hi.step.scale m_size).mul (Step.const (slope_abs hs))).mono (by norm_num) (by norm_num)
  have he : ∀ᶠ y in 𝓝 x, HasDerivAt u (u y*g y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    apply ((P_der (box_pos (z_mem hy (Ioo_subset_Icc_self hs)))).comp y (z_der y s)).congr_deriv
    unfold u g
    ring
  have hu : |u x| ≤ 30 := (abs_of_pos (P_pos _)).le.trans (P_bound hm).2
  have hu' : Step u x 30 60000 :=
    ⟨hu,_,(prod hu hg.val).trans (by norm_num),he.self_of_nhds⟩
  have hP : Jet u x 30 60000 (2*10^8) :=
    ⟨hu,_,(hu'.mul hg).mono (by norm_num) (by norm_num),he⟩
  have hH := ((Jet.const (prod m1 a3_size)).add (hz.scale (prod m_size a4_size))).add
    (hz.sq.scale (prod m2 a5_size))
  unfold G
  simp only [div_eq_mul_inv,←inv_pow]
  exact ((hP.mul hH).mul hi.sq).mono (by norm_num) (by norm_num) (by norm_num)

/-- Differentiating the quotient after cancelling the common s²
keeps the estimates uniform as s approaches zero. -/
private theorem Djet (hx : x ∈ band) (hs : s ∈ I) :
    Jet (fun y => D y s) x (10^5) (2*10^5) (10^9) := by
  let g := fun y => Chart.m*Ym*y⁻¹*(z y s)⁻¹
  have hm := z_mem hx (Ioo_subset_Icc_self hs)
  have hn := x_mem hx
  have hy : |Ym| ≤ 1 := abs_le.mpr ⟨by linarith only [Ym_bounds.1],by linarith only [Ym_bounds.2]⟩
  have hX : Step (fun y => y) x 1 1 := ⟨box_abs hn,1,by norm_num,hasDerivAt_id' x⟩
  have hi := hX.inv (box_pos hn).ne' (box_inv hn)
  have hj := (zjet hx hs).step.inv (box_pos hm).ne' (box_inv hm)
  have hg : Step g x 4000 16000 :=
    ((hi.scale (prod m_size hy)).mul hj).mono (by norm_num) (by norm_num)
  have hd : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => D t s) (E y s*g y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    apply (D_der hy hs).congr_deriv
    simp only [g,div_eq_mul_inv,mul_inv_rev]
    ring
  have hu := E_bound hx (Ioo_subset_Icc_self hs)
  have hE : Step (fun y => E y s) x 30 (2*10^5) := by
    refine ⟨hu,_,(prod (prod hu hg.val) (sq_abs hs)).trans (by norm_num),?_⟩
    rw [show (fun y => E y s) = (fun y => D y s*s^2+1) by
      funext y; rw [D,div_mul_cancel₀ _ (pow_ne_zero _ hs.1.ne'),sub_add_cancel]]
    exact (hd.self_of_nhds.mul_const (s^2)).add_const 1
  exact ⟨D_bound hx (Ioo_subset_Icc_self hs),_,(hE.mul hg).mono (by norm_num) (by norm_num),hd⟩

private theorem Vjet (hx : x ∈ band) (hs : s ∈ I) :
    Jet (fun y => V y s) x 2 (10^10) (10^24) := by
  have hh : |x-A| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hq : |q/delta| ≤ 2 := abs_le.mpr ⟨by linarith only [ratio_bound.1],ratio_bound.2⟩
  have hr : Jet (fun y => rad y s) x (10^6) (10^6) (10^10) :=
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
  have hH : ContDiff ℝ 2 H₂ := by unfold H₂ Dyadic.ChordForm.H; fun_prop
  have hG : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => G (z p.1 p.2)) (x,s) :=
    (hP.mul (hH.contDiffAt.comp (x,s) hu)).div (hu.pow 2) (pow_ne_zero _ hz)
  exact ((((contDiffAt_const.mul (contDiffAt_fst.sub contDiffAt_const)).mul
    (contDiffAt_snd.pow 2)).mul hG).mul hV)

#print axioms jet
end
end PeakEarly.Crest
