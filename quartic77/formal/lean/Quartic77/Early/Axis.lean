import Quartic77.Model.Partials
import Quartic77.Early.Mass
import Quartic77.Model.Partials
import Quartic77.Early.Sizes
import Quartic77.Exterior.PKArc
import Mathlib.Analysis.Calculus.ParametricIntegral

/- Adapted from Quartic75.Exterior PEBodyBasic, PEBodyRoot, PEBodyJet, PEBodyBand, PEBodyFixed, PEBodyAxis. -/


/-! # Bounds on both axes from the ellipse to the lower peak -/
namespace Early77.Body
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F z v : ℝ}

def rad (F z : ℝ) := (q*(1-z)-1-kAt F z)/delta

theorem idelta : |delta⁻¹| ≤ 1/9 := by
  rw [abs_of_pos (inv_pos.mpr Quartic77.Fixed.Dyadic.ChordForm.delta_pos),← one_div]
  exact one_div_le_one_div_of_le (by norm_num) PK77.delta_range.1.le

theorem k_anti (F : ℝ) (hz : 0 < z) (hv : z ≤ v) : kAt F v ≤ kAt F z :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log hz hv) F) Chart.m_pos.le)

theorem k_lower (h : Good F) (hp : 0 < z) (hz : z ≤ Z F) : 1/2 ≤ kAt F z := by
  have he := k_anti F hp hz
  rw [h.kAt_Z] at he
  exact (Locate.kl ⟨h.left.1.le,h.left.2.le⟩).1.le.trans he

theorem k_upper (h : Good F) (hz : a F ≤ z) : kAt F z ≤ 13 := by
  have he := k_anti F h.turns.pos hz
  rw [← h.turns.lo] at he
  linarith only [he,Peak77.q_bounds.2,mul_pos Peak77.Coords.q_pos h.turns.pos]

theorem L_range : 1/100 ≤ L ∧ L ≤ 2/100 := by
  have hp := Peak77.Coords.p_pos
  have h : (1:ℝ)/p ≤ 99/100 := (div_le_iff₀ hp).mpr (by linarith only [Peak77.p_bounds.1])
  have h' : (98:ℝ)/100 ≤ 1/p := (le_div_iff₀ hp).mpr (by linarith only [Peak77.p_bounds.2])
  change _ ≤ 1-1/p ∧ 1-1/p ≤ _
  constructor <;> linarith only [h,h']

theorem u_le_e (F z : ℝ) : uAbs F z ≤ ue z :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_self _ (Peak77.Nominal.kAt_pos ..).le)
    Quartic77.Fixed.Dyadic.ChordForm.delta_pos.le)

theorem w_le_a (F z : ℝ) : we z ≤ wAbs F z :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_add_of_nonneg_right (Peak77.Nominal.kAt_pos ..).le)
    Quartic77.Fixed.Dyadic.ChordForm.delta_pos.le)

theorem ue_upper (hz : 0 ≤ z) : ue z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
  linarith only [PK77.delta_range.1,Peak77.q_bounds.2,mul_nonneg Peak77.Coords.q_pos.le hz]

theorem we_upper (hz : z ≤ 1) : we z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
  linarith only [PK77.delta_range.1,mul_le_mul_of_nonneg_left hz Peak77.Coords.p_pos.le]

theorem wAbs_upper (h : Good F) (hl : a F ≤ z) (hr : z ≤ 1) : wAbs F z ≤ 2 := by
  apply (Real.sqrt_le_sqrt (y:=4) ?_).trans (by norm_num)
  apply (div_le_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
  linarith only [PK77.delta_range.1,mul_le_mul_of_nonneg_left hr Peak77.Coords.p_pos.le,k_upper h hl]

theorem we_lower (hz : 1/40 ≤ z) : 1/100 ≤ we z := by
  have h : (1/100:ℝ)^2 ≤ (1-p+p*z)/delta := (le_div_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
    (by linarith only [Peak77.p_bounds.2,PK77.delta_range.2,mul_le_mul_of_nonneg_left hz Peak77.Coords.p_pos.le])
  exact (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt h)

theorem ym_rad (h : Good F) : (1/100:ℝ)^2 ≤ rad F Ym := by
  have hk := k_anti F h.Y_pos h.yr_gt.le
  rw [h.kAt_Y] at hk
  have hh : -K (r F) ≤ 6/10^85 := (Locate.kr ⟨h.right.1.le,h.right.2.le⟩).2
  apply (le_div_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
  have hv' : Ym ≤ 9045/10000 := by
    rw [Ym,Low77.Q_eq]
    change 1-d^2-(epX false)^2 ≤ 9045/10000
    nlinarith only [Peak77.d_sharp.1,Low77.ep_left.2]
  have hv := mul_le_mul_of_nonneg_left hv' Peak77.Coords.q_pos.le
  linarith only [hk,hh,hv,PK77.delta_range.2,Peak77.q_sharp.1]

end
end Early77.Body

/-! # A weighted second derivative estimate for a vanishing radical -/
namespace Early77.Body
open Late77.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {l d M N V : ℝ} {f : ℝ → ℝ}

/-- The lower bound on the radical and the upper bound on the derivative
    of its argument both carry the factor d. One power of d then suffices
    to absorb the denominator in the second derivative. -/
theorem weighted_root (h : Jet f l M N (10^15)) (hd : 0 < d) (hd' : d ≤ 1)
    (hr : 1/100*d ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 2)
    (hV : N ≤ V*(2*Real.sqrt (f l))) :
    Jet (fun x => d*Real.sqrt (f x)) l 2 V (50*(10^15+2*V*V)) := by
  obtain ⟨g,hs,he⟩ := h.der
  let r := fun x => Real.sqrt (f x)
  let v := fun x => g x/(2*r x)
  have hp : 0 < r l := (mul_pos (by norm_num) hd).trans_le hr
  have hg : f l ≠ 0 := (Real.sqrt_pos.mp hp).ne'
  have hpos : 0 < 2*r l := by positivity
  have hv : ∀ᶠ x in 𝓝 l, HasDerivAt r (v x) x := by
    filter_upwards [he,he.self_of_nhds.continuousAt.eventually_ne hg] with x hx hn
    exact hx.sqrt hn
  have vb : |v l| ≤ V := by
    unfold v
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    exact hs.val.trans hV
  obtain ⟨u,hu,du⟩ := hs.der
  have dv : HasDerivAt v ((u-2*(v l)^2)/(2*r l)) l := by
    apply (du.div (hv.self_of_nhds.const_mul 2) hpos.ne').congr_deriv
    unfold v
    field_simp
  have hh : |d/(2*r l)| ≤ 50 := by
    rw [abs_of_pos (div_pos hd hpos),div_le_iff₀ hpos]
    linarith only [hr]
  have db : |d*((u-2*(v l)^2)/(2*r l))| ≤ 50*(10^15+2*V*V) := by
    rw [show d*((u-2*(v l)^2)/(2*r l)) = d/(2*r l)*(u-2*(v l)*(v l)) by ring]
    exact prod hh (minus hu (prod (prod (show |(2:ℝ)| ≤ 2 by norm_num) vb) vb))
  have hd1 := (abs_of_pos hd).le.trans hd'
  have hdv : Step (fun x => d*v x) l V (50*(10^15+2*V*V)) :=
    ⟨(prod hd1 vb).trans (by norm_num),_,db,dv.const_mul _⟩
  exact ⟨(prod hd1 ((abs_of_pos hp).le.trans hr')).trans (by norm_num),
    _,hdv,hv.mono (fun _ hx => hx.const_mul d)⟩

theorem regular_root (h : Jet f l M (2*10^6) (10^15))
    (hr : 1/100 ≤ Real.sqrt (f l)) (hr' : Real.sqrt (f l) ≤ 2) :
    Jet (fun x => Real.sqrt (f x)) l 2 (10^8) (10^19) := by
  have hv := weighted_root (d:=1) (V:=10^8) h (by norm_num) le_rfl (by simpa only [mul_one] using hr)
    hr' (by linarith only [hr])
  simp only [one_mul] at hv
  exact hv.mono le_rfl le_rfl (by norm_num)

end
end Early77.Body

/-! # Uniform height estimates along a moving integration coordinate -/
namespace Early77.Body
open Quartic77.Fixed Set Filter Late77.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ} {z : ℝ → ℝ}

structure Track (z : ℝ → ℝ) (F : ℝ) : Prop where
  jet : Jet z F 1 20 (10^9)
  lo : a F ≤ z F
  hi : z F ≤ 1

theorem inv_bound {x d : ℝ} (hd : 0 < d) (h : 1/d ≤ x) : |x⁻¹| ≤ d := by
  have hp := (one_div_pos.mpr hd).trans_le h
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  linarith only [(div_le_iff₀ hd).mp h]

theorem Track.pos (h : Track z F) (hg : Good F) : 0 < z F := hg.turns.pos.trans_le h.lo
theorem Track.inv (h : Track z F) (hg : Good F) : Jet (fun x => (z x)⁻¹) F 21 9000 (10^12) := by
  have hp := inv_bound (d:=21) (by norm_num) (show 1/21 ≤ z F by linarith only [h.lo,hg.small])
  exact (h.jet.inv (h.pos hg).ne' hp).mono le_rfl (by norm_num) (by norm_num)

theorem Track.poly {x y w : ℝ} (h : Track z F) (hx : |x| ≤ 6) (hy : |y| ≤ 6) (hw : |w| ≤ 6) :
    Jet (fun t => Quartic77.Fixed.Dyadic.ChordForm.H x y w (z t)) F (6*10^4) (2*10^6) (10^14) := by
  have hz := h.jet
  have h' := ((Jet.const (prod m1 hx)).add (hz.scale (prod m_size hy))).add (hz.sq.scale (prod m2 hw))
  exact h'.mono (by norm_num) (by norm_num) (by norm_num)

theorem kder {g : ℝ} (h : HasDerivAt z g F) (hz : 0 < z F) :
    HasDerivAt (fun x => kAt x (z x)) (kAt F (z F)*(Chart.m*(1-g/z F))) F :=
  (((hasDerivAt_id' F).sub (h.log hz.ne')).const_mul Chart.m).exp

theorem Track.kjet (h : Track z F) (hg : Good F) :
    Jet (fun x => kAt x (z x)) F 13 (17*10^6) (10^15) := by
  obtain ⟨g,hs,hd⟩ := h.jet.der
  let v := fun x => Chart.m*(1-g x/z x)
  have hu : Step v F 1300000 (64*10^12) := by
    have hh := ((Step.const (show |(1:ℝ)| ≤ 1 by norm_num)).sub (hs.mul (h.inv hg).step)).scale m_size
    unfold v
    simp only [div_eq_mul_inv]
    exact hh.mono (by norm_num) (by norm_num)
  have he : ∀ᶠ x in 𝓝 F, HasDerivAt (fun u => kAt u (z u)) (kAt x (z x)*v x) x := by
    filter_upwards [hd,hd.self_of_nhds.continuousAt.eventually (lt_mem_nhds (h.pos hg))] with x hx hp
    exact kder hx hp
  have hk : |kAt F (z F)| ≤ 13 := by rw [abs_of_pos (Peak77.Nominal.kAt_pos ..)]; exact k_upper hg h.lo
  have hw : Step (fun x => kAt x (z x)) F 13 (17*10^6) :=
    ⟨hk,_,(prod hk hu.val).trans (by norm_num),he.self_of_nhds⟩
  exact ⟨hk,_,(hw.mul hu).mono (by norm_num) (by norm_num),he⟩

private lemma one : |(1:ℝ)| ≤ 1 := by norm_num

theorem Track.radjet (h : Track z F) (hg : Good F) :
    Jet (fun x => rad x (z x)) F 5 (2*10^6) (10^15) := by
  have hu := (((Jet.const one).sub h.jet).scale PK77.Arc.q_size).sub (Jet.const one)
  unfold rad
  simp only [div_eq_mul_inv]
  exact ((hu.sub (h.kjet hg)).mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)

theorem Track.uejet (h : Track z F) (hg : Good F) (hl : 1/100 ≤ ue (z F)) :
    Jet (fun x => ue (z x)) F 2 (10^8) (10^19) := by
  have hu := (((Jet.const one).sub h.jet).scale PK77.Arc.q_size).sub (Jet.const one)
  have hv : Jet (fun x => (q*(1-z x)-1)/delta) F 5 (2*10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv hl (ue_upper (h.pos hg).le)

theorem Track.wejet (h : Track z F) (hg : Good F) : Jet (fun x => we (z x)) F 2 (10^8) (10^19) := by
  have hu := (Jet.const (minus one PK77.Arc.p_size)).add (h.jet.scale PK77.Arc.p_size)
  have hv : Jet (fun x => (1-p+p*z x)/delta) F 5 (2*10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact (hu.mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv (we_lower (by linarith only [h.lo,hg.small])) (we_upper h.hi)

theorem Track.wjet (h : Track z F) (hg : Good F) :
    Jet (fun x => wAbs x (z x)) F 2 (10^8) (10^19) := by
  have hu := (Jet.const (minus one PK77.Arc.p_size)).add (h.jet.scale PK77.Arc.p_size)
  have hv : Jet (fun x => (1-p+p*z x+kAt x (z x))/delta) F 5 (2*10^6) (10^15) := by
    simp only [div_eq_mul_inv]
    exact ((hu.add (h.kjet hg)).mul (Jet.const idelta)).mono (by norm_num) (by norm_num) (by norm_num)
  exact regular_root hv ((we_lower (by linarith only [h.lo,hg.small])).trans (w_le_a _ _))
    (wAbs_upper hg h.lo h.hi)

theorem Track.ujet (h : Track z F) (hg : Good F) (hl : 1/100 ≤ uAbs F (z F)) :
    Jet (fun x => uAbs x (z x)) F 2 (10^8) (10^19) :=
  regular_root (h.radjet hg) hl ((u_le_e _ _).trans (ue_upper (h.pos hg).le))

end
end Early77.Body

/-! # The two regimes for the U radical -/
namespace Early77
open Quartic77.Fixed Set Body
noncomputable section
set_option autoImplicit false
variable {F z v s : ℝ}

private lemma concave (F : ℝ) (hz : 0 < z) (hv : 0 < v) (hs : s ∈ Icc (0:ℝ) 1) :
    s*rad F z +(1-s)*rad F v ≤ rad F (s*z+(1-s)*v) := by
  have h := k_chord F hz hv hs
  unfold rad
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right Quartic77.Fixed.Dyadic.ChordForm.delta_pos]
  linarith only [h]

private lemma zrad (h : Good F) : (2/10:ℝ)^2 ≤ rad F (Z F) := by
  have hh := h.wallU_l
  rw [← h.uAbs_Z] at hh
  have hp : 0 < rad F (Z F) := Real.sqrt_pos.mp (lt_of_lt_of_le (by norm_num) hh)
  have hu : (uAbs F (Z F))^2 = rad F (Z F) := Real.sq_sqrt hp.le
  nlinarith only [hh,hu]

theorem Good.Ym_uAbs (h : Good F) : 1/100 ≤ uAbs F Ym :=
  (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt (ym_rad h))

theorem Good.patch_u (h : Good F) (hz : z ∈ Icc (Z F) Ym) : 1/100 ≤ uAbs F z := by
  have hm := h.ZY.trans h.yr_gt
  obtain ⟨s,hs,he⟩ := interpolate hm hz
  have h1 := concave F h.Zp (h.Zp.trans hm) hs
  rw [← he] at h1
  have hh : (1/100:ℝ)^2 ≤ rad F z := by
    linarith only [h1,mul_le_mul_of_nonneg_left (zrad h) hs.1,
      mul_le_mul_of_nonneg_left (ym_rad h) (sub_nonneg.mpr hs.2),hs.1]
  exact (le_of_eq (Real.sqrt_sq (by norm_num)).symm).trans (Real.sqrt_le_sqrt hh)

theorem Good.low_u (h : Good F) (hs : s ∈ Icc (0:ℝ) 1) : 2/10*s ≤ uAbs F (lowZ F s) := by
  have ht : s^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩
  have h1 := concave F h.Zp h.turns.pos ht
  rw [show s^2*Z F+(1-s^2)*a F = lowZ F s by unfold lowZ; ring,
    show rad F (a F)=0 by simp only [rad,h.turns.lo,sub_self,zero_div]] at h1
  have hh : (2/10*s)^2 ≤ rad F (lowZ F s) := by
    linarith only [h1,mul_le_mul_of_nonneg_left (zrad h) ht.1]
  exact (le_of_eq (Real.sqrt_sq (mul_nonneg (by norm_num) hs.1)).symm).trans (Real.sqrt_le_sqrt hh)

end
end Early77

/-! # Differentiation on the open interval under affine or quadratic substitution

The two boundary points have measure zero. Interior smoothness and
constant majorants therefore suffice for differentiation twice.
-/
namespace Early77.Body
open Function Filter Set MeasureTheory
open scoped Topology
open Cap77 (d1)
noncomputable section
set_option autoImplicit false
variable {l s : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}
local notation "I" => Ioo (0:ℝ) 1

def fixed (f : ℝ → ℝ → ℝ) (l : ℝ) := ∫ s in (0:ℝ)..1, f l s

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

theorem fixed_der (ht : Good l)
    (hf : ∀ x, Good x → ∀ s ∈ I, ContDiffAt ℝ 1 (uncurry f) (x,s))
    (h0 : ∀ s ∈ I, |f l s| ≤ C)
    (h1 : ∀ x, Good x → ∀ s ∈ I, |d1 f x s| ≤ C) :
    HasDerivAt (fixed f) (fixed (d1 f) l) l := by
  have hm x (h : Good x) := measurable (fun s hs => (hf x h s hs).continuousAt)
  have hm' := measurable (fun s hs => partial_cont (hf l ht s hs))
  have ha : ∀ᵐ s ∂(volume.restrict I), s ∈ I := ae_restrict_mem measurableSet_Ioo
  have hc : Integrable (fun _ : ℝ => C) (volume.restrict I) := integrableOn_const (by simp)
  have hi := hc.mono' (hm l ht) (ha.mono (fun s hs => h0 s hs))
  have hb : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x}, ‖d1 f x s‖ ≤ C :=
    ha.mono fun s hs x hx => h1 x hx s hs
  have hd : ∀ᵐ s ∂(volume.restrict I), ∀ x ∈ {x | Good x},
      HasDerivAt (fun z => f z s) (d1 f x s) x :=
    ha.mono fun s hs x hx => Cap77.d1_has (hf x hx s hs).differentiableAt_one
  rw [open_integral,open_integral]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s:={x | Good x}) ht.eventually (ht.eventually.mono hm) hi hm' hb hc hd).2

theorem fixed_bound (h : ∀ s ∈ I, |f l s| ≤ C) : |fixed f l| ≤ C := by
  rw [open_integral]
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=I) (f:=f l)
    (by simp) (fun s hs => h s hs)
  simpa [measureReal_def] using hb

open Late77.ArcSize

/-- The derivatives on the open interval determine the height derivatives
    of the integral. The function need not be smooth at either endpoint. -/
theorem fixed_jet (ht : Good l)
    (hf : ∀ x, Good x → ∀ s ∈ I, ContDiffAt ℝ 2 (uncurry f) (x,s))
    (hj : ∀ x, Good x → ∀ s ∈ I, Jet (fun t => f t s) x C C C) : Jet (fixed f) l C C C := by
  have h1 x (h : Good x) : HasDerivAt (fixed f) (fixed (d1 f) x) x :=
    fixed_der h (fun z hz s hs => (hf z hz s hs).of_le (by norm_num))
      (fun s hs => (hj x h s hs).val) (fun z hz s hs => (hj z hz s hs).step.first)
  have h2 : HasDerivAt (fixed (d1 f)) (fixed (d1 (d1 f)) l) l :=
    fixed_der ht (fun z hz s hs => Cap77.d1_smooth (hf z hz s hs))
      (fun s hs => (hj l ht s hs).step.first) (fun z hz s hs => (hj z hz s hs).second)
  exact ⟨fixed_bound (fun s hs => (hj l ht s hs).val),_,
    ⟨fixed_bound (fun s hs => (hj l ht s hs).step.first),_,
      fixed_bound (fun s hs => (hj l ht s hs).second),h2⟩,ht.eventually.mono h1⟩

end
end Early77.Body

/-! # Tracking intervals whose endpoints depend on height -/
namespace Early77.Body
open Function Set Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s : ℝ} {v w : ℝ → ℝ}

structure Axis (v : ℝ → ℝ) (F : ℝ) : Prop where
  lo : a F ≤ v F
  hi : v F ≤ 1
  jet : Jet v F 1 4 (3*10^8)
  smooth : ContDiffAt ℝ 2 v F

def mix (v w : ℝ → ℝ) (F s : ℝ) := v F + (w F-v F)*s

theorem mix_mem (h : v F ≤ w F) (hs : s ∈ Icc (0:ℝ) 1) : mix v w F s ∈ Icc (v F) (w F) := by
  unfold mix
  constructor <;> nlinarith only [h,hs.1,hs.2]

theorem Axis.track (h : Axis v F) : Track v F :=
  ⟨h.jet.mono le_rfl (by norm_num) (by norm_num),h.lo,h.hi⟩

theorem Axis.mix (hv : Axis v F) (hw : Axis w F) (hg : Good F) (ho : v F ≤ w F)
    (hs : s ∈ Icc (0:ℝ) 1) : Track (fun x => Body.mix v w x s) F := by
  have h := mix_mem ho hs
  have hl := hv.lo.trans h.1
  have hu := h.2.trans hw.hi
  have ha : |Body.mix v w F s| ≤ 1 := (abs_of_pos (hg.turns.pos.trans_le hl)).le.trans hu
  have hb := hv.jet.add ((hw.jet.sub hv.jet).mul (Jet.const ((abs_of_nonneg hs.1).le.trans hs.2)))
  refine ⟨⟨ha,?_⟩,hl,hu⟩
  exact (hb.mono le_rfl (by norm_num) (by norm_num)).der

theorem Axis.lift (hv : Axis v F) (s : ℝ) : ContDiffAt ℝ 2 (fun p : ℝ×ℝ => v p.1) (F,s) :=
  hv.smooth.comp (f:=Prod.fst) (F,s) contDiffAt_fst

theorem Axis.smoothMix (hv : Axis v F) (hw : Axis w F) (s : ℝ) :
    ContDiffAt ℝ 2 (uncurry (Body.mix v w)) (F,s) :=
  (hv.lift s).add (((hw.lift s).sub (hv.lift s)).mul contDiffAt_snd)

theorem low_mem (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) : lowZ F s ∈ Icc (a F) (Z F) :=
  mix_mem (v:=a) (w:=Z) ht.lower.le ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩

theorem k_smooth {z : ℝ} (hp : 0 < z) : ContDiffAt ℝ 2 (uncurry kAt) (F,z) :=
  (contDiffAt_const.mul (contDiffAt_fst.sub (contDiffAt_snd.log hp.ne'))).exp

theorem u_smooth {z : ℝ} (hp : 0 < z) (hu : 0 < uAbs F z) : ContDiffAt ℝ 2 (uncurry uAbs) (F,z) := by
  have h := k_smooth (F:=F) hp
  have hv : ContDiffAt ℝ 2 (uncurry rad) (F,z) :=
    (((contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).sub contDiffAt_const).sub h).div_const _
  exact hv.sqrt (Real.sqrt_pos.mp hu).ne'

theorem eu_smooth {z : ℝ} (hu : 0 < ue z) : ContDiffAt ℝ 2 ue z := by
  have h : ContDiffAt ℝ 2 (fun z => (q*(1-z)-1)/delta) z := by fun_prop
  exact h.sqrt (Real.sqrt_pos.mp hu).ne'

theorem ew_smooth {z : ℝ} (hw : 0 < we z) : ContDiffAt ℝ 2 we z := by
  have h : ContDiffAt ℝ 2 (fun z => (1-p+p*z)/delta) z := by fun_prop
  exact h.sqrt (Real.sqrt_pos.mp hw).ne'

theorem wa_smooth {z : ℝ} (hp : 0 < z) (hw : 0 < wAbs F z) : ContDiffAt ℝ 2 (uncurry wAbs) (F,z) := by
  have hv : ContDiffAt ℝ 2 (fun v : ℝ×ℝ => (1-p+p*v.2+kAt v.1 v.2)/delta) (F,z) :=
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).add (k_smooth hp)).div_const _
  exact hv.sqrt (Real.sqrt_pos.mp hw).ne'

theorem h1_smooth : ContDiff ℝ 2 H₁ := by unfold H₁ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
theorem h2_smooth : ContDiff ℝ 2 H₂ := by unfold H₂ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop

end
end Early77.Body
