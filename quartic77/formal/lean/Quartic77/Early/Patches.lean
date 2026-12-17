import Quartic77.Early.Ellipses
import Quartic77.Early.Crest
import Quartic77.Early.Wall

/- Adapted from Quartic75.Exterior PEPatchSpan, PEPatchPoint, PEPatch, PESumWall. -/


/-! # The fixed upper endpoint of the middle-panel approximation -/
namespace Early77.Verify.Middle
open Quartic77.Fixed Set MeasureTheory Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F s z : ℝ}

def integrand (F z : ℝ) := EW F z-EU F z
def unit (F s : ℝ) := (patchC F).gap*integrand F ((patchC F).z s)

theorem ordered (ht : Good F) : (patchC F).validRange :=
  ⟨by change 1/40 ≤ Z F; linarith only [ht.lower,ht.small],(ht.ZY.trans ht.yr_gt).le⟩

theorem mem (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) : (patchC F).z s ∈ Icc (Z F) Ym :=
  Body.mix_mem (v:=Z) (w:=fun _ => Ym) (ht.ZY.trans ht.yr_gt).le hs

theorem phase (ht : Good F) (hs : s ∈ Icc (0:ℝ) 1) :
    (patchC F).phase s = kAt F ((patchC F).z s) := by
  change -K (l F)*((Z F+(Ym-Z F)*0)/(patchC F).z s)^Chart.m = _
  rw [mul_zero,add_zero,← ht.kAt_Z,LowPhase.kin F ht.Zp (ht.Zp.trans_le (mem ht hs).1)]

theorem int_cont (ht : Good F) (hz : z ∈ Icc (Z F) Ym) : ContinuousAt (integrand F) z :=
  (((Body.EW_smooth ht hz).sub (Body.EU_smooth ht hz)).continuousAt.comp_of_eq
    (continuousAt_const.prodMk continuousAt_id) rfl)

theorem unit_cont (ht : Good F) : ContinuousOn (unit F) (Icc (0:ℝ) 1) := by
  intro s hs
  have hz : ContinuousAt ((patchC F).z) s := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  exact ((int_cont ht (mem ht hs)).comp hz).const_mul _ |>.continuousWithinAt

theorem unit_eq (F : ℝ) : (∫ s in (0:ℝ)..1, unit F s) = ∫ z in Z F..Ym, integrand F z := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (a:=(0:ℝ)) (b:=1) (integrand F) (Ym-Z F) (Z F)
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [show Z F + (Ym-Z F) = Ym by ring] at he
  unfold unit
  rw [intervalIntegral.integral_const_mul]
  exact he

theorem Y_gap (ht : Good F) : |Ym-Y F| ≤ 1/10^80 := by
  rw [Ym,Y,Low77.Q_eq,Low77.Q_eq,show
    (1-(Data.d:ℝ)^2-(epX false)^2) - (1-(Data.d:ℝ)^2-(r F)^2) =
      (epX false-r F)*(-epX false-r F) by ring]
  have ha : |epX false-r F| ≤ 1/10^85 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.right.2.le)]
    linarith only [ht.right.1]
  have hb : |-epX false-r F| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Low77.ep_left.1,Low77.ep_left.2,ht.right.1,ht.right.2]
  exact (prod ha hb).trans (by norm_num)

private lemma int_size (ht : Good F) (hz : z ∈ Icc (Z F) Ym) :
    |integrand F z| ≤ 10^10 ∧ |EU F z| ≤ 10^10 := by
  have hu : z ≤ 1 := by linarith only [hz.2,Ym_bounds.2]
  have hc : Body.Track (fun _ => z) F :=
    ⟨(Jet.const ((abs_of_pos (ht.Zp.trans_le hz.1)).le.trans hu)).mono
      le_rfl (by norm_num) (by norm_num),ht.lower.le.trans hz.1,hu⟩
  have h₁ := (hc.EUjet ht hz).val
  have h₂ := (hc.EWjet ht).val
  exact ⟨(minus h₂ h₁).trans (by norm_num),h₁.trans (by norm_num)⟩

private lemma tail_size (ht : Good F) {f : ℝ → ℝ}
    (hf : ∀ z ∈ Icc (Z F) Ym, |f z| ≤ 10^10) : |∫ z in Y F..Ym, f z| ≤ 1/10^70 := by
  have hb : |∫ z in Y F..Ym, f z| ≤ 10^10*|Ym-Y F| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const (f:=f)
    intro t ht'
    have hv := uIoc_subset_uIcc ht'
    rw [uIcc_of_le ht.yr_gt.le] at hv
    exact hf _ ⟨ht.ZY.le.trans hv.1,hv.2⟩
  linarith only [hb,Y_gap ht]

theorem endpoint_error (ht : Good F) :
    |(∫ s in (0:ℝ)..1, unit F s)-patch F| ≤ 3/10^70 := by
  have hi {x y : ℝ} (hx : Z F ≤ x) (ho : x ≤ y) (hy : y ≤ Ym) :
      IntervalIntegrable (integrand F) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ho]
    exact fun _ hz => (int_cont ht ⟨hx.trans hz.1,hz.2.trans hy⟩).continuousWithinAt
  rw [unit_eq,← intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl ht.ZY.le ht.yr_gt.le) (hi ht.ZY.le ht.yr_gt.le le_rfl)]
  rw [show patch F = (∫ z in Z F..Y F, integrand F z) - 2*(∫ z in Y F..Ym, EU F z) by rfl,
    show ∀ u v w : ℝ, u+v-(u-2*w) = v+2*w by intros; ring]
  have h₁ := tail_size ht (fun _ hz => (int_size ht hz).1)
  have h₂ := tail_size ht (fun _ hz => (int_size ht hz).2)
  exact (plus h₁ (prod (show |(2:ℝ)| ≤ 2 by norm_num) h₂)).trans (by norm_num)

end
end Early77.Verify.Middle

/-! # Pointwise error in the rationalized middle-panel values -/
namespace Early77.Verify
open Quartic77.Fixed Set Late77.ArcSize
noncomputable section
set_option autoImplicit false
variable {F z h j e b u w f g : ℝ}

private lemma quotient_error {S T H : ℝ} (hz : 1/25 ≤ z) (hz' : z ≤ 1)
    (ht : 1/100 ≤ T) (hs : |S-T| ≤ 3000*tol)
    (hf : |f| ≤ 10^6) (he : |delta*z^2*S*f-h*H| ≤ tol) :
    |f-h*(H/(z^2*delta*T))| ≤ 1/10^85 := by
  have ha : 1/1000 ≤ z^2 := by nlinarith only [hz]
  have hb := mul_le_mul ha PK77.delta_range.1.le (by norm_num) (sq_nonneg z)
  have hd : 1/20000 ≤ z^2*delta*T := by
    have := mul_le_mul hb ht (by norm_num) (mul_nonneg (sq_nonneg z) Quartic77.Fixed.Dyadic.ChordForm.delta_pos.le)
    linarith only [this]
  have hp : 0 < z^2*delta*T := lt_of_lt_of_le (by norm_num) hd
  have hu : |z^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (by linarith only [hz]) hz'
  have hv : |delta| ≤ 12 := (abs_of_pos Quartic77.Fixed.Dyadic.ChordForm.delta_pos).le.trans PK77.delta_range.2.le
  have hh : |z^2*delta*T*f-h*H| ≤ 1/10^90 := by
    rw [show z^2*delta*T*f-h*H = (delta*z^2*S*f-h*H)-delta*z^2*(S-T)*f by ring]
    exact (minus he (prod (prod (prod hv hu) hs) hf)).trans (by norm_num [tol])
  rw [←mul_div_assoc,show f-h*H/(z^2*delta*T) =
    (z^2*delta*T*f-h*H)/(z^2*delta*T) by rw [sub_div,mul_div_cancel_left₀ _ hp.ne']]
  rw [div_eq_mul_inv]
  exact (prod hh (Body.inv_bound (by norm_num) hd)).trans (by norm_num)

theorem Patch.errors (hp : Patch z h j e b u w f g) (ht : Good F) (hz : z ∈ Icc (Z F) Ym)
    (hj : |j-kAt F z| ≤ tol) :
    |f-h*EU F z| ≤ 1/10^85 ∧ |g-h*EW F z| ≤ 1/10^85 := by
  have hl : 1/25 ≤ z := by linarith only [ht.small,ht.lower,hz.1]
  have hr : z ≤ 1 := by linarith only [hz.2,Ym_bounds.2]
  have hu := ht.patch_u hz
  have he := hu.trans (Body.u_le_e F z)
  have hb := Body.we_lower (z:=z) (by linarith only [hl])
  have hw := hb.trans (Body.w_le_a F z)
  obtain ⟨he',hb'⟩ := hp.roots.errors (by linarith only [hl]) (hz.2.trans Ym_bounds.2.le)
  have hj' := abs_le.mp hj
  have hU : |delta*u^2-(q*(1-z)-1-kAt F z)| ≤ 2*tol := by
    have hv := abs_le.mp hp.eu
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hj'.1,hj'.2]
  have hW : |delta*w^2-(1-p+p*z+kAt F z)| ≤ 2*tol := by
    have hv := abs_le.mp hp.ew
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hj'.1,hj'.2]
  have hu' : |u-uAbs F z| ≤ 1000*(2*tol) :=
    root_error hp.up (show 1/1000 ≤ uAbs F z by linarith only [hu]) hU
  have hw' : |w-wAbs F z| ≤ 1000*(2*tol) :=
    root_error hp.wp (show 1/1000 ≤ wAbs F z by linarith only [hw]) hW
  have hu'' : |(e+u)-(ue z+uAbs F z)| ≤ 3000*tol := by
    rw [show e+u-(ue z+uAbs F z) = (e-ue z)+(u-uAbs F z) by ring]
    exact (plus he' hu').trans (le_of_eq (by ring))
  have hw'' : |(b+w)-(we z+wAbs F z)| ≤ 3000*tol := by
    rw [show b+w-(we z+wAbs F z) = (b-we z)+(w-wAbs F z) by ring]
    exact (plus hb' hw').trans (le_of_eq (by ring))
  exact ⟨quotient_error hl hr (by linarith only [hu,he]) hu'' hp.fb hp.uf,
    quotient_error hl hr (by linarith only [hw,hb]) hw'' hp.gb hp.wg⟩

end
end Early77.Verify

/-! # Certified integral error for the middle correction -/
namespace Early77.Verify
open Set
noncomputable section
set_option autoImplicit false
variable {F v jf : ℝ}

theorem Middle.estimate (ht : Good F) : Estimate (patchC F) (Middle.unit F) (2/10^85) := by
  intro s hs d _ j w hj hw
  rw [Middle.phase ht hs] at hj
  obtain ⟨e,b,u,W,f,g,hp,he⟩ := hw
  obtain ⟨hf,hg⟩ := hp.errors ht (Middle.mem ht hs) hj
  rw [he,Middle.unit,Middle.integrand,←mul_assoc,mul_sub,
    show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
  exact (Late77.ArcSize.minus hg hf).trans (by norm_num)

theorem Sum.patch_error (p : Sum (patchC F) jf v) (ht : Good F) :
    |v - patch F| ≤ 1/10^49 := by
  have ha := p.error (Middle.ordered ht) (Middle.unit_cont ht) (Middle.estimate ht) (by norm_num)
  have hb := Middle.endpoint_error ht
  exact (abs_sub_le v (∫ s in (0:ℝ)..1, Middle.unit F s) (patch F)).trans
    ((add_le_add ha hb).trans (by norm_num))

end
end Early77.Verify

/-! # Integral enclosures for the regular wall and the top correction -/
namespace Early77.Verify
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false
variable {F s jf v : ℝ}
local notation "I" => Icc (0:ℝ) 1

private theorem clear_den {D N v : ℝ} (hd : 1/1000 ≤ D) (hv : |D*v-N| ≤ tol) :
    |v-N/D| ≤ 1000*tol := by
  have hp : 0 < D := by linarith only [hd]
  rw [show D*v-N = D*(v-N/D) by field_simp,abs_mul,abs_of_pos hp] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right hd (abs_nonneg (v-N/D))]

private def wallFun (F s : ℝ) := (wallC F).gap * regular ((wallC F).line s)

private theorem wall_mem (ht : Good F) (hs : s ∈ I) : (wallC F).line s ∈ Sizes.band := by
  have hl := ht.contacts.order.trans ht.right.2
  have hp := (sub_nonneg.mpr hl.le)
  change l F+(epX false-l F)*s ∈ Sizes.band
  exact ⟨by linarith only [(Sizes.lmem ht).1,mul_nonneg hp hs.1],
    by linarith only [Sizes.epmem.2,mul_le_mul_of_nonneg_left hs.2 hp]⟩

private theorem wall_cont (ht : Good F) : ContinuousOn (wallFun F) I := by
  intro s hs
  have hh := (regular_diff (wall_mem ht hs)).continuousAt
  have hl : ContinuousAt (wallC F).line s := by unfold Curve.line; fun_prop
  exact (continuousAt_const.mul (hh.comp hl)).continuousWithinAt

private theorem wall_est (ht : Good F) : Estimate (wallC F) (wallFun F) (1000*tol) := by
  intro s hs d _ j v _ hv
  have hh := wall_mem ht hs
  change |Dreg ((wallC F).line s)*v - d*(wallC F).gap*Nreg ((wallC F).line s)| ≤ tol at hv
  rw [wallFun,regular_formula hh,←mul_assoc,←mul_div_assoc]
  exact clear_den (Dreg_lower hh) hv

private theorem wall_int (F : ℝ) : (∫ s in (0:ℝ)..1, wallFun F s) = part (l F) := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (a:=(0:ℝ)) (b:=1) regular (epX false-l F) (l F)
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rw [show l F + (epX false - l F) = epX false by ring] at he
  unfold wallFun
  rw [intervalIntegral.integral_const_mul]
  exact he

theorem Sum.wall (p : Sum (wallC F) jf v) (ht : Good F) :
    |v + B (l F)/K (l F) - Low77.Fractions.sl - (Data.g:ℝ)/Ym - approxWall F| ≤ 1/10^49 := by
  have ha := p.error True.intro (wall_cont ht) (wall_est ht) (by unfold tol; positivity)
  rw [wall_int] at ha
  rw [show v + B (l F)/K (l F) - Low77.Fractions.sl - (Data.g:ℝ)/Ym - approxWall F =
    v-part (l F) by unfold approxWall part; ring]
  exact ha.trans (by norm_num [tol])

private def dens (u : ℝ) := H₂ (EllipseRef77.zu u)/(q*(EllipseRef77.zu u)^2)
private def topFun (s : ℝ) := (-2*Crest.v)*dens (Crest.v*s)

private theorem top_lower (hs : s ∈ I) : 1/1000 ≤ q*(EllipseRef77.zu (Crest.v*s))^2 := by
  rw [←Crest.z_ref]
  have hl := Crest.Ym_bounds.1.trans_le (Crest.z_seg Crest.A_band hs).1
  have hq : 1 ≤ q := by linarith only [Peak77.q_bounds.1]
  exact (show (1:ℝ)/1000 ≤ (Crest.z A s)^2 by nlinarith only [hl]).trans
    (le_mul_of_one_le_left (sq_nonneg _) hq)

private theorem top_cont : ContinuousOn topFun I := by
  intro s hs
  have hp : q*(EllipseRef77.zu (Crest.v*s))^2 ≠ 0 := by linarith only [top_lower hs]
  have hu : ContinuousAt (fun s => EllipseRef77.zu (Crest.v*s)) s := by
    unfold EllipseRef77.zu
    fun_prop
  have hh : Continuous H₂ := by unfold H₂ Quartic77.Fixed.Dyadic.ChordForm.H; fun_prop
  have hv := (hh.continuousAt.comp hu).div ((hu.pow 2).const_mul q) hp
  exact (hv.const_mul (-2*Crest.v)).continuousWithinAt

private theorem top_est : Estimate topC topFun (1000*tol) := by
  intro s hs d _ j v _ hv
  change |q*(EllipseRef77.zu (Crest.v*s))^2*v + 2*(d*(Crest.v-0))*H₂ (EllipseRef77.zu (Crest.v*s))| ≤ tol at hv
  rw [sub_zero,←sub_neg_eq_add] at hv
  have he := clear_den (top_lower hs) hv
  unfold topFun dens
  convert he using 1
  congr 1
  ring

private theorem top_int : (∫ s in (0:ℝ)..1, topFun s) = Early77.top := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) dens Crest.v
  simp only [smul_eq_mul,mul_zero,mul_one] at he
  unfold topFun
  rw [intervalIntegral.integral_const_mul,mul_assoc,he]
  rfl

theorem Sum.top (p : Sum topC jf v) : |v-Early77.top| ≤ 1/10^49 := by
  have hh := p.error True.intro top_cont top_est (by unfold tol; positivity)
  rw [top_int] at hh
  exact hh.trans (by norm_num [tol])

end
end Early77.Verify
