import Quartic77.Early.Axis
import Quartic77.Early.Regular
import Quartic77.Macro.LOAxisBase

/- Adapted from Quartic75.Exterior PEBodyMiddle, PEBodyTips, PEBodyTurn, PEBodyLow, PEBodyFlux, PEBodyPatch. -/


/-! # Estimates for the rationalized middle-interval corrections -/
namespace Early77.Body
open Function Set Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F t : ℝ} {z : ℝ → ℝ}

private lemma quotJet (h : Track z F) (hg : Good F) {f g : ℝ → ℝ}
    (hf : Jet f F (6*10^4) (2*10^6) (10^14))
    (hd : Jet g F (2+2) (10^8+10^8) (10^19+10^19)) (hl : 1/100 ≤ g F) :
    Jet (fun x => f x/((z x)^2*delta*g x)) F (10^9) (10^20) (10^30) := by
  have hv := hd.inv (ne_of_gt (lt_of_lt_of_le (by norm_num) hl)) (inv_bound (by norm_num) hl)
  have hh := ((hf.mul (h.inv hg).sq).mul (Jet.const idelta)).mul hv
  rw [show (fun x => f x/((z x)^2*delta*g x)) =
      (fun x => f x*((z x)⁻¹)^2*delta⁻¹*(g x)⁻¹) by
        funext x; simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

theorem Track.EUjet (h : Track z F) (hg : Good F) (hl : z F ∈ Icc (Z F) Ym) :
    Jet (fun x => EU x (z x)) F (10^9) (10^20) (10^30) := by
  have hu := hg.patch_u hl
  have he := hu.trans (u_le_e F (z F))
  exact quotJet h hg (h.poly a3_size a4_size a5_size) ((h.uejet hg he).add (h.ujet hg hu))
    (show 1/100 ≤ ue (z F)+uAbs F (z F) by linarith only [hu,he])

theorem Track.EWjet (h : Track z F) (hg : Good F) :
    Jet (fun x => EW x (z x)) F (10^9) (10^20) (10^30) := by
  have he := we_lower (z:=z F) (by linarith only [h.lo,hg.small])
  exact quotJet h hg (h.poly a0_size a1_size a2_size) ((h.wejet hg).add (h.wjet hg))
    (show 1/100 ≤ we (z F)+wAbs F (z F) by linarith only [he,w_le_a F (z F)])

theorem EU_smooth (hg : Good F) (ht : t ∈ Icc (Z F) Ym) :
    ContDiffAt ℝ 2 (uncurry EU) (F,t) := by
  have hp := hg.Zp.trans_le ht.1
  have hu : 0 < uAbs F t := lt_of_lt_of_le (by norm_num) (hg.patch_u ht)
  have he := hu.trans_le (u_le_e F t)
  have hb : ContDiffAt ℝ 2 (fun x : ℝ×ℝ => x.2^2*delta) (F,t) := by fun_prop
  exact (h2_smooth.contDiffAt.comp (f:=Prod.snd) (F,t) contDiffAt_snd).div
    (hb.mul (((eu_smooth he).comp (f:=Prod.snd) (F,t) contDiffAt_snd).add (u_smooth hp hu)))
    (mul_pos (mul_pos (sq_pos_of_pos hp) Quartic77.Fixed.Dyadic.ChordForm.delta_pos) (add_pos he hu)).ne'

theorem EW_smooth (hg : Good F) (ht : t ∈ Icc (Z F) Ym) :
    ContDiffAt ℝ 2 (uncurry EW) (F,t) := by
  have hp := hg.Zp.trans_le ht.1
  have he : 0 < we t :=
    lt_of_lt_of_le (by norm_num) (we_lower (by linarith only [ht.1,hg.small,hg.lower]))
  have hw := he.trans_le (w_le_a F t)
  have hb : ContDiffAt ℝ 2 (fun x : ℝ×ℝ => x.2^2*delta) (F,t) := by fun_prop
  exact (h1_smooth.contDiffAt.comp (f:=Prod.snd) (F,t) contDiffAt_snd).div
    (hb.mul (((ew_smooth he).comp (f:=Prod.snd) (F,t) contDiffAt_snd).add (wa_smooth hp hw)))
    (mul_pos (mul_pos (sq_pos_of_pos hp) Quartic77.Fixed.Dyadic.ChordForm.delta_pos) (add_pos he hw)).ne'

end
end Early77.Body

/-! # The endpoints of the normalized peak integrals -/
namespace Early77.Body
open Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F : ℝ} {v : ℝ → ℝ}

theorem axis_a (h : Good F) : Axis a F := by
  have hu : a F ≤ 1 := by linarith only [h.lower,h.zl]
  have hj : Jet a F 1 2 (10^8) :=
    ⟨(abs_of_pos h.turns.pos).le.trans hu,deriv a,
      ⟨h.a_bound,_,h.a2_bound,h.a_der2.hasDerivAt⟩,
      h.eventually.mono fun _ ht => ht.a_der.differentiableAt.hasDerivAt⟩
  exact ⟨le_rfl,hu,hj.mono le_rfl (by norm_num) (by norm_num),h.a_smooth⟩

private lemma qaxis (h : Good F) (hl : a F ≤ Q (v F)) (hu : Q (v F) ≤ 1)
    (hv : Jet v F 1 2 (10^8)) (hs : ContDiffAt ℝ 2 v F) : Axis (fun x => Q (v x)) F := by
  have he : (fun x => Q (v x)) = fun x => 1-d^2-(v x)^2 := funext fun _ => Low77.Q_eq _
  have hb : |1-d^2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [Peak77.d_bounds.1,Peak77.d_bounds.2]
  have hj := (Jet.const hb).sub hv.sq
  refine ⟨hl,hu,⟨(abs_of_pos (h.turns.pos.trans_le hl)).le.trans hu,?_⟩,?_⟩
  · rw [he]
    exact (hj.mono le_rfl (by norm_num) (by norm_num)).der
  · rw [he]
    exact contDiffAt_const.sub (hs.pow 2)

theorem axis_Z (h : Good F) : Axis Z F := by
  have hv : |l F| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [h.left.1,h.left.2]
  have hj : Jet l F 1 2 (10^8) := ⟨hv,deriv l,
    ⟨h.l_bound,_,h.l2_bound,h.l_der2.hasDerivAt⟩,
    h.eventually.mono fun _ ht => ht.l_der.differentiableAt.hasDerivAt⟩
  exact qaxis h h.lower.le (show Z F ≤ 1 by linarith only [h.zl]) hj h.l_smooth

theorem axis_Y (h : Good F) : Axis Y F := by
  have hv : |r F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [h.right.1,h.right.2,Low77.ep_left.1,Low77.ep_left.2]
  have hj : Jet r F 1 2 (10^8) := ⟨hv,deriv r,
    ⟨h.r_bound.trans (by norm_num),_,h.r2_bound,h.r_der2.hasDerivAt⟩,
    h.eventually.mono fun _ ht => ht.r_der.differentiableAt.hasDerivAt⟩
  exact qaxis h (h.lower.trans h.ZY).le (show Y F ≤ 1 by linarith only [h.yr_gt,Ym_bounds.2])
    hj h.r_smooth

theorem axis_M (h : Good F) : Axis (fun _ => Ym) F := by
  have hi : Ym ≤ 1 := by linarith only [Ym_bounds.2]
  have hv : |Ym| ≤ 1 := (abs_of_pos (h.Zp.trans (h.ZY.trans h.yr_gt))).le.trans hi
  exact ⟨(h.lower.trans (h.ZY.trans h.yr_gt)).le,hi,
    (Jet.const hv).mono le_rfl (by norm_num) (by norm_num),contDiffAt_const⟩

end
end Early77.Body

/-! # Vanishing of the height derivative at the lower turn -/
namespace Early77.Body
open Quartic77.Fixed Set Filter Late77.ArcSize
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}
local notation "I" => Icc (0:ℝ) 1

def lz (F s : ℝ) := deriv a F+(deriv Z F-deriv a F)*s^2
def lr (F s : ℝ) := (-q*lz F s-kAt F (lowZ F s)*(Chart.m*(1-lz F s/lowZ F s)))/delta

theorem low_track (ht : Good F) (hs : s ∈ I) : Track (fun x => lowZ x s) F :=
  (axis_a ht).mix (axis_Z ht) ht ht.lower.le ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩

theorem lz_der (ht : Good F) (s : ℝ) :
    HasDerivAt (fun x => lowZ x s) (lz F s) F := by
  have ha := ht.a_der.differentiableAt.hasDerivAt
  have hz := ((axis_Z ht).smooth.differentiableAt (by norm_num)).hasDerivAt
  exact ha.add ((hz.sub ha).mul_const (s^2))

theorem lr_der (ht : Good F) (hs : s ∈ I) :
    HasDerivAt (fun x => rad x (lowZ x s)) (lr F s) F := by
  have hd := lz_der ht s
  have kh := kder hd ((low_track ht hs).pos ht)
  exact (((((hd.const_sub 1).const_mul q).sub_const 1).sub kh).div_const delta).congr_deriv
    (by unfold lr; ring)

theorem lr_zero (h : Good F) : lr F 0 = 0 := by
  have he : (fun x => rad x (lowZ x 0)) =ᶠ[𝓝 F] fun _ => 0 := by
    filter_upwards [h.eventually] with x hx
    simp only [lowZ,zero_pow two_ne_zero,mul_zero,add_zero,rad,hx.turns.lo,sub_self,zero_div]
  exact (lr_der h (by norm_num)).unique ((hasDerivAt_const F 0).congr_of_eventuallyEq he)

private lemma thin (ht : Good F) : Z F-a F ≤ 1/200 := by
  have ha := ht.turns.pos
  have hz := ha.trans ht.lower
  have hi := Real.log_le_sub_one_of_pos (div_pos ha hz)
  rw [Real.log_div ha.ne' hz.ne'] at hi
  have he : Z F - a F ≤ (Z F-a F)/Z F := (le_div_iff₀ hz).mpr (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.lower.le)
      (show 0 ≤ 1-Z F by linarith only [ht.zl])])
  rw [sub_div,div_self hz.ne'] at he
  have hu := Real.log_le_log (Peak77.Nominal.kAt_pos F (a F)) (k_upper ht le_rfl)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<1/2) (k_lower ht hz le_rfl)
  have hm : -(1:ℝ) ≤ Real.log (1/2) := by
    rw [one_div,Real.log_inv]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [Peak77.Nominal.kAt,Real.log_exp,Chart.m_eq] at hl hu
  linarith only [hi,he,hl,hu,hm,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)]

private lemma zs (ht : Good F) (hs : s ∈ I) : Step (lowZ F) s 1 (1/100) := by
  have hv := (low_track ht hs).jet.val
  have hd : HasDerivAt (lowZ F) ((Z F-a F)*(2*s)) s :=
    ((((hasDerivAt_id' s).pow 2).const_mul (Z F-a F)).const_add (a F)).congr_deriv (by ring)
  have h : |Z F-a F| ≤ 1/200 := by rw [abs_of_pos (sub_pos.mpr ht.lower)]; exact thin ht
  refine ⟨hv,_,?_,hd⟩
  exact (prod h (prod (show |(2:ℝ)| ≤ 2 by norm_num)
    ((abs_of_nonneg hs.1).le.trans hs.2))).trans (by norm_num)

private lemma ls (ht : Good F) (hs : s ∈ I) : Step (lz F) s 12 16 := by
  have ha := (axis_a ht).jet.step.first
  have hz := (axis_Z ht).jet.step.first
  have hi : Step (fun x => x) s 1 1 :=
    ⟨(abs_of_nonneg hs.1).le.trans hs.2,1,by norm_num,hasDerivAt_id' s⟩
  exact ((Step.const ha).add (hi.sq.scale (minus hz ha))).mono (by norm_num) (by norm_num)

private lemma ks (ht : Good F) (hs : s ∈ I) :
    Step (fun t => kAt F (lowZ F t)) s 13 8190 := by
  obtain ⟨v,hv,hd⟩ := (zs ht hs).der
  have h := low_track ht hs
  have hk := (h.kjet ht).val
  have hu := (h.inv ht).val
  have hh := (((hd.log (h.pos ht).ne').const_sub F).const_mul Chart.m).exp
  refine ⟨hk,_,?_,hh⟩
  change |kAt F (lowZ F s)*(Chart.m*(-(v/lowZ F s)))| ≤ _
  rw [div_eq_mul_inv]
  exact (prod hk (prod m_size ((abs_neg _).le.trans (prod hv hu)))).trans (by norm_num)

private lemma lr_s (ht : Good F) (hs : s ∈ I) : Step (lr F) s (2*10^6) (10^9) := by
  have h := low_track ht hs
  have hu := (zs ht hs).inv (h.pos ht).ne' (h.inv ht).val
  have hz := ls ht hs
  have ho : |(1:ℝ)| ≤ 1 := by norm_num
  have hv := ((Step.const ho).sub (hz.mul hu)).scale m_size
  have hh := (hz.scale ((abs_neg q).le.trans PK77.Arc.q_size)).sub ((ks ht hs).mul hv)
  unfold lr
  simp only [div_eq_mul_inv]
  exact (hh.mul (Step.const idelta)).mono (by norm_num) (by norm_num)

theorem lr_bound (ht : Good F) (hs : s ∈ I) : |lr F s| ≤ 10^9*s := by
  have hd (u : ℝ) (hu : u ∈ I) := (lr_s ht hu).der.choose_spec.2.differentiableAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖deriv (lr F) u‖ ≤ 10^9 := (lr_s ht hu).first
  have h : |lr F s-lr F 0| ≤ 10^9*|s-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hd hb (convex_Icc _ _) (by norm_num) hs
  simpa only [lr_zero ht,sub_zero,abs_of_nonneg hs.1] using h

end
end Early77.Body

/-! # Quadratic substitution at the lower turning point -/
namespace Early77.Body
open Function Set Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s : ℝ}

theorem low_ujet (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun x => s*uAbs x (lowZ x s)) F 2 (3*10^9) (10^21) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have h := low_track ht hii
  have hl := ht.low_u hii
  have hr : uAbs F (lowZ F s) ≤ 2 := (u_le_e _ _).trans (ue_upper (h.pos ht).le)
  have hv : Jet (fun x => rad x (lowZ x s)) F 5 (10^9*s) (10^15) := by
    obtain ⟨ha,g,hg,hd⟩ := h.radjet ht
    have he := hd.self_of_nhds.unique (lr_der ht hii)
    exact ⟨ha,g,⟨he.symm ▸ lr_bound ht hii,hg.der⟩,hd⟩
  have hw := weighted_root (V:=3*10^9) hv hs.1 hs.2.le
    (show 1/100*s ≤ uAbs F (lowZ F s) by linarith only [hl,hs.1]) hr
    (show 10^9*s ≤ 3*10^9*(2*uAbs F (lowZ F s)) by linarith only [hl,hs.1])
  exact hw.mono le_rfl le_rfl (by norm_num)

theorem Track.kinv {z : ℝ → ℝ} (h : Track z F) (ht : Good F) (hl : z F ≤ Z F) :
    Jet (fun x => (kAt x (z x))⁻¹) F 2 (10^8) (10^16) := by
  have hn := (Peak77.Nominal.kAt_pos F (z F)).ne'
  have hb := inv_bound (d:=2) (by norm_num) (k_lower ht (h.pos ht) hl)
  exact ((h.kjet ht).inv hn hb).mono le_rfl (by norm_num) (by norm_num)

theorem Dlo_jet (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    Jet (fun x => Dlo x s) F (10^31) (10^31) (10^31) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have h := low_track ht hii
  have hp := h.poly a3_size a4_size a5_size
  have hi := (h.inv ht).sq
  have hk := h.kinv ht (low_mem ht hii).2
  have hz := ((axis_Z ht).jet.sub (axis_a ht).jet).scale (show |(4:ℝ)| ≤ 4 by norm_num)
  have hv := (((hz.mul (low_ujet ht hs)).mul hp).mul hi).mul hk
  rw [show (fun x => Dlo x s) = (fun x =>
    4*(Z x-a x)*(s*uAbs x (lowZ x s))*H₂ (lowZ x s)*((lowZ x s)⁻¹)^2*(kAt x (lowZ x s))⁻¹) by
      funext x; simp only [Dlo,uD,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hv.mono (by norm_num) (by norm_num) (by norm_num)

theorem Dlo_smooth (ht : Good F) (hs : s ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (uncurry Dlo) (F,s) := by
  have hii : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hz : 0 < lowZ F s := (low_track ht hii).pos ht
  have hu : 0 < uAbs F (lowZ F s) := (mul_pos (by norm_num) hs.1).trans_le (ht.low_u hii)
  have ha := (axis_a ht).lift s
  have hd := ((axis_Z ht).lift s).sub ha
  have hh : ContDiffAt ℝ 2 (uncurry lowZ) (F,s) := ha.add (hd.mul (contDiffAt_snd.pow 2))
  have hp : ContDiffAt ℝ 2 (uncurry uD) (F,lowZ F s) :=
    ((h2_smooth.contDiffAt.comp (f:=Prod.snd) (F,lowZ F s) contDiffAt_snd).mul (u_smooth hz hu)).div
      ((contDiffAt_snd.pow 2).mul (k_smooth hz))
      (mul_pos (sq_pos_of_pos hz) (Peak77.Nominal.kAt_pos ..)).ne'
  exact ((contDiffAt_const.mul hd).mul contDiffAt_snd).mul
    (hp.comp (f:=fun p : ℝ×ℝ => (p.1,lowZ p.1 p.2)) (F,s) (contDiffAt_fst.prodMk hh))

theorem low_jet (ht : Good F) : Jet low F (10^31) (10^31) (10^31) :=
  fixed_jet ht (fun _ h _ hs => Dlo_smooth h hs) (fun _ h _ hs => Dlo_jet h hs)

end
end Early77.Body

/-! # Height derivatives of normalized ellipse integrals -/
namespace Early77.Body
open Quartic77.Fixed Late77.ArcSize Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

def flux (x : ℝ) := (H₂ (Z x)*ue (Z x)+H₁ (Z x)*we (Z x))/((Z x)^2*kAt x (Z x))

theorem flux_eq (ht : Good F) : flux F = (eU (Z F)+eW (Z F))/weight F := by
  have hz := ht.Zp
  have hk := Peak77.Nominal.kAt_pos F (Z F)
  rw [flux,eU,eW,←weight_eq F hz,Real.rpow_sub hz,Real.rpow_two]
  field_simp

theorem flux_step (ht : Good F) : Step flux F (10^9) (10^17) := by
  have h := (axis_Z ht).track
  have hu := (ht.patch_u ⟨le_rfl,(ht.ZY.trans ht.yr_gt).le⟩).trans (u_le_e F (Z F))
  have ha := (h.poly a3_size a4_size a5_size).step.mul (h.uejet ht hu).step
  have hb := (h.poly a0_size a1_size a2_size).step.mul (h.wejet ht).step
  have hv := ((ha.add hb).mul (h.inv ht).step.sq).mul (h.kinv ht le_rfl).step
  rw [show flux = (fun x => (H₂ (Z x)*ue (Z x)+H₁ (Z x)*we (Z x))*
    ((Z x)⁻¹)^2*(kAt x (Z x))⁻¹) by
      funext x; simp only [flux,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring]
  exact hv.mono (by norm_num) (by norm_num)

theorem base_has (ht : Good F) : HasDerivAt base (flux F*deriv Z F-Chart.m*base F) F := by
  have hc : Continuous (fun z => eU z+eW z) := eU_cont.add eW_cont
  have hv := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) L (Z F))
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hz := ((axis_Z ht).smooth.differentiableAt (by norm_num)).hasDerivAt
  have hp := Low77.weight_pos F
  apply ((hv.comp F hz).div (Low77.weight_der F) hp.ne').congr_deriv
  rw [flux_eq ht,base]
  dsimp only [Function.comp_apply]
  field_simp

theorem jump_has (F : ℝ) : HasDerivAt jump (-Chart.m*jump F) F := by
  have hp := Low77.weight_pos F
  apply ((hasDerivAt_const F Sp).div (Low77.weight_der F) hp.ne').congr_deriv
  unfold jump
  field_simp
  ring

theorem derive_step {f : ℝ → ℝ} {a' b' c' : ℝ} (h : Jet f F a' b' c') : Step (deriv f) F b' c' := by
  obtain ⟨g,hg,hd⟩ := h.der
  have he : deriv f =ᶠ[𝓝 F] g := hd.mono fun _ hv => hv.deriv
  obtain ⟨v,hv,h'⟩ := hg.der
  exact ⟨he.self_of_nhds.symm ▸ hg.val, v, hv, h'.congr_of_eventuallyEq he⟩

end
end Early77.Body

/-! # Moving middle intervals after affine substitution -/
namespace Early77.Body
open Function Set Late77.ArcSize
noncomputable section
set_option autoImplicit false

private def signD (i : Bool) (x t : ℝ) := if i then EW x t - EU x t else EU x t
private def pull (i : Bool) (v w : ℝ → ℝ) (x s : ℝ) := (w x-v x)*signD i x (mix v w x s)

variable {F s : ℝ} {v w : ℝ → ℝ}

private lemma span (i : Bool) (ht : Good F)
    (hh : ∀ x, Good x → Axis v x ∧ Axis w x ∧ Z x ≤ v x ∧ v x ≤ w x ∧ w x ≤ Ym) :
    Jet (fun x => ∫ z in v x..w x, signD i x z) F (10^31) (10^31) (10^31) := by
  have he : (fun x => ∫ z in v x..w x, signD i x z) = fixed (pull i v w) := by
    funext x
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1)
      (signD i x) (w x-v x) (v x)
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at h
    unfold fixed pull mix
    rw [intervalIntegral.integral_const_mul,← h]
    simp only [add_comm (v x)]
  rw [he]
  apply fixed_jet ht
  · intro x hx s hs
    obtain ⟨hv,hw,hl,ho,hr⟩ := hh x hx
    have hm := mix_mem ho ⟨hs.1.le,hs.2.le⟩
    have hq : mix v w x s ∈ Icc (Z x) Ym := ⟨hl.trans hm.1,hm.2.trans hr⟩
    have hf : ContDiffAt ℝ 2 (uncurry (signD i)) (x,mix v w x s) := by
      cases i
      · exact EU_smooth hx hq
      · exact (EW_smooth hx hq).sub (EU_smooth hx hq)
    exact ((hw.lift s).sub (hv.lift s)).mul
      (hf.comp (f:=fun p : ℝ×ℝ => (p.1,mix v w p.1 p.2)) (x,s)
        (contDiffAt_fst.prodMk (hv.smoothMix hw s)))
  · intro x hx s hs
    obtain ⟨hv,hw,hl,ho,hr⟩ := hh x hx
    have hm := mix_mem ho ⟨hs.1.le,hs.2.le⟩
    have hq : mix v w x s ∈ Icc (Z x) Ym := ⟨hl.trans hm.1,hm.2.trans hr⟩
    have ht' := hv.mix hw hx ho ⟨hs.1.le,hs.2.le⟩
    have hu := ht'.EUjet hx hq
    have hw' := ht'.EWjet hx
    have he' := hw.jet.sub hv.jet
    cases i
    · exact (he'.mul hu).mono (by norm_num) (by norm_num) (by norm_num)
    · exact (he'.mul (hw'.sub hu)).mono (by norm_num) (by norm_num) (by norm_num)

theorem patch_jet (h : Good F) : Jet patch F (3*10^31) (3*10^31) (3*10^31) := by
  have hl := span (v:=Z) (w:=Y) true h
    (fun _ ht => ⟨axis_Z ht,axis_Y ht,le_rfl,ht.ZY.le,ht.yr_gt.le⟩)
  have hr := span (v:=Y) (w:=fun _ => Ym) false h
    (fun _ ht => ⟨axis_Y ht,axis_M ht,ht.ZY.le,ht.yr_gt.le,le_rfl⟩)
  have hh := hl.sub (hr.scale (show |(2:ℝ)| ≤ 2 by norm_num))
  exact hh.mono (by norm_num) (by norm_num) (by norm_num)

end
end Early77.Body
