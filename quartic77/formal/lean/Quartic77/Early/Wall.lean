import Quartic77.Early.Integrals
import Quartic77.Exterior.PKWall
import Quartic77.Macro.Wall
import Quartic77.Macro.LOPower
import Quartic77.Macro.LOShiftBase

/- Adapted from Quartic75.Exterior PEShiftBase, PEShiftStep, PEShift, PEWall. -/


/-! # A normalized derivative for displacement of the right contact -/
namespace Early77.Shift
open Quartic77.Fixed Filter Set
open Quartic77.Fixed.Dyadic.ChordForm (E H wallU_deriv wallW_deriv)
open Low77.Fractions (sl N N_eq)
open Low77 (load)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {t F : ℝ}

def push (t : ℝ) := N t+(Data.g:ℝ)*Q t*K' t +
  Q' t*(H₁ (Q t)*(we (Q t)+wallW t)-H₂ (Q t)*(ue (Q t)+wallU t))
def ratio (t : ℝ) := -push t / load t

private theorem quadratic (a b c : ℝ) :
    HasDerivAt (fun s => a + b*Q s + c*(Q s)^2) ((b+2*c*Q t)*Q' t) t := by
  have hq := Late77.Q_der t
  apply (((hasDerivAt_const t a).add (hq.const_mul b)).add
    ((hq.pow 2).const_mul c)).congr_deriv
  ring

private theorem eu_der (hq : 0 < Q t) : HasDerivAt eu
    ((Q t)^(Chart.m-2:ℝ)*(N t+(Data.g:ℝ)*Q t*K' t +
      Q' t*(H₁ (Q t)*wallW t-H₂ (Q t)*wallU t))) t := by
  have hm := Chart.m_pos.ne'
  have ha := quadratic (t:=t) Data.a0 Data.a1 Data.a2
  have hb := quadratic (t:=t) Data.a3 Data.a4 Data.a5
  have hc := (ha.mul (wallW_deriv t)).sub (hb.mul (wallU_deriv t))
  have hd := ((hc.const_mul Chart.m).sub (Late77.T_der t)).div
    ((Late77.Q_der t).const_mul Chart.m) (mul_ne_zero hm hq.ne')
  apply (((Late77.Q_der t).rpow_const (p:=Chart.m) (Or.inl hq.ne')).mul hd).congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.div_apply]
  rw [Low77.powers₁ hq,Low77.powers₂ hq,N_eq,Late77.omega_eq]
  simp only [Aux.A1,Aux.A2,H₁,H₂,H]
  field_simp
  ring

theorem S_der (hq : 0 < Q t) : HasDerivAt S ((Q t)^(Chart.m-2:ℝ)*push t) t := by
  have hu := intervalIntegral.integral_hasDerivAt_left
    (eU_cont.intervalIntegrable (μ:=MeasureTheory.volume) (Q t) A)
    eU_cont.stronglyMeasurable.stronglyMeasurableAtFilter eU_cont.continuousAt
  have hw := intervalIntegral.integral_hasDerivAt_right
    (eW_cont.intervalIntegrable (μ:=MeasureTheory.volume) L (Q t))
    eW_cont.stronglyMeasurable.stronglyMeasurableAtFilter eW_cont.continuousAt
  have hd := ((eu_der hq).add_const (∫ z in L..A, eU z)).add (hu.comp t (Late77.Q_der t))
  apply (hd.add (hw.comp t (Late77.Q_der t))).congr_deriv
  unfold push eU eW
  ring

theorem edge : epX false ∈ Locate.right := ⟨sub_le_self _ (by norm_num),le_rfl⟩
theorem wall_box (ht : t ∈ Locate.right) : t ∈ PK77.band := by
  constructor <;> linarith only [ht.1,ht.2,Low77.ep_left.1,Low77.ep_left.2]

theorem load_eq (t : ℝ) : load t = Q t*PK77.den t := by
  unfold load PK77.den
  ring

theorem load_lower (ht : t ∈ Locate.right) : 1/2 ≤ load t := by
  have hu := wall_box ht
  have hq := (Locate.qr ht).1
  have hs := (Locate.kp_size (u:=t) (by linarith only [hu.1]) (by linarith only [hu.2])).1
  have hk := Locate.kr ht
  have he : |K t| ≤ 6/10^85 := abs_le.mpr ⟨by linarith only [hk.2],by linarith only [hk.1,ht.2]⟩
  have ha := Late77.ArcSize.prod
    (Late77.ArcSize.prod Late77.ArcSize.m_size he) (PK77.qsmall hu)
  have hb : 8/10 ≤ PK77.den t := by
    change 8/10 ≤ Q t*K' t + Chart.m*K t*Q' t
    nlinarith only [hq,hs,(abs_le.mp ha).1]
  rw [load_eq]
  nlinarith only [hb,hq]

theorem edge_ratio : ratio (epX false) = -sl - (Data.g:ℝ)/Ym := by
  let x := epX false
  have hx : K x = 0 := EllipseRef77.epX_K false
  have hq : 0 < Q x := EllipseRef77.epX_Q_pos false
  have ha : ue (Q x) = -wallU x := by
    rw [show Q x = EllipseRef77.zu (wallU x) from (EllipseRef77.epX_Q false).1,
      Ellipse.ue_zu,abs_of_neg (show wallU x < 0 from Ellipse.x_left true)]
  have hb : we (Q x) = -wallW x := by
    rw [show Q x = EllipseRef77.zw (wallW x) from (EllipseRef77.epX_Q false).2,
      Ellipse.we_zw,abs_of_neg (show wallW x < 0 from Ellipse.x_left false)]
  have hd : K' x = Quartic77.Fixed.Dyadic.Contact.a*(epX true-x) := by
    have hk := Late77.K_der x
    rw [show K = _ from funext Low77.K_split] at hk
    have he := hk.unique ((((hasDerivAt_id' x).sub_const x).const_mul Quartic77.Fixed.Dyadic.Contact.a).mul
      ((hasDerivAt_id' x).const_sub (epX true)))
    linarith only [he]
  have hp := (PK77.kslope (wall_box edge)).1.ne'
  change K' x ≠ 0 at hp
  change ratio x = -(N x / (Quartic77.Fixed.Dyadic.Contact.a*(epX true-x)*(Q x)^2)) - (Data.g:ℝ)/Q x
  rw [← hd,ratio,push,load,hx,ha,hb]
  simp only [neg_add_cancel,mul_zero,sub_zero,add_zero]
  field_simp
  ring

end
end Early77.Shift

/-! # Lipschitz estimate for the normalized shift on the thin contact interval -/
namespace Early77.Shift
open Quartic77.Fixed Set Late77.ArcSize PK77.WallSize
open Low77.Fractions (N N_eq)
open Low77 (load)
open Late77.WallSize (g_size invm)
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem u_low (ht : t ∈ Locate.right) : 1/1000 ≤ ue (Q t) := by
  have hm : 954/10000 ≤ 1-Q t := by linarith only [(Locate.qr ht).2]
  have he := mul_le_mul Peak77.q_bounds.1.le hm (by norm_num) Peak77.Coords.q_pos.le
  have hd : 1/10^6 ≤ (q*(1-Q t)-1)/delta := by
    apply (le_div_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr
    linarith only [he,PK77.delta_range.2]
  unfold ue
  nlinarith only [Real.sqrt_nonneg ((q*(1-Q t)-1)/delta),hd,
    Real.sq_sqrt (le_trans (by norm_num) hd)]

private theorem root_step {g : ℝ → ℝ} {M : ℝ} (hg : Step g t M 100)
    (hl : 1/1000 ≤ Real.sqrt (g t)) (hu : Real.sqrt (g t) ≤ 2) :
    Step (fun t => Real.sqrt (g t)) t 2 (10^5) := by
  have hp : 0 < Real.sqrt (g t) := lt_of_lt_of_le (by norm_num) hl
  obtain ⟨z,hz,h⟩ := hg.der
  have hh : 0 < 2*Real.sqrt (g t) := by positivity
  refine ⟨(abs_of_pos hp).le.trans hu,_,?_,h.sqrt (Real.sqrt_pos.mp hp).ne'⟩
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
  linarith only [hz,hl]

private theorem uw_step (ht : t ∈ Locate.right) :
    Step (fun t => ue (Q t)) t 2 (10^5) ∧ Step (fun t => we (Q t)) t 2 (10^5) := by
  have hu := wall_box ht
  have hz := (qjet hu).step
  have h1 := Step.const (l:=t) (show |(1:ℝ)| ≤ 1 by norm_num)
  have hd := Step.const (l:=t) Body.idelta
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak77.Coords.q_pos]; linarith only [Peak77.q_bounds.2]
  have hp : |p| ≤ 13 := abs_le.mpr ⟨by linarith only [Peak77.p_bounds.1],by linarith only [Peak77.p_bounds.2]⟩
  have ha : Step (fun t => (q*(1-Q t)-1)/delta) t 100 100 := by
    simp only [div_eq_mul_inv]
    exact ((((h1.sub hz).scale hq).sub h1).mul hd).mono (by norm_num) (by norm_num)
  have hb : Step (fun t => (1-p+p*Q t)/delta) t 100 100 := by
    simp only [div_eq_mul_inv]
    exact (((h1.sub (Step.const hp)).add (hz.scale hp)).mul hd).mono (by norm_num) (by norm_num)
  have hh := Body.we_lower (z:=Q t) (by linarith only [(Locate.qr ht).1])
  exact ⟨root_step ha (u_low ht) (Body.ue_upper (PK77.Qp hu).le),
    root_step hb ((by norm_num : (1:ℝ)/1000 ≤ 1/100).trans hh) (Body.we_upper (PK77.Q_both hu).2)⟩

private theorem Hstep {a b c : ℝ} (ht : t ∈ PK77.band)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Step (fun t => Quartic77.Fixed.Dyadic.ChordForm.H a b c (Q t)) t (10^6) (10^6) := by
  have h := (qjet ht).step
  exact (((Step.const (prod m1 ha)).add (h.scale (prod m_size hb))).add
    (h.sq.scale (prod m2 hc))).mono (by norm_num) (by norm_num)

private theorem nstep (ht : t ∈ PK77.band) : Step N t (10^6) (10^6) := by
  rw [show N = _ from funext N_eq]
  simp only [div_eq_mul_inv,one_mul]
  have h := ((omstep ht).sub ((Tstep ht).mul (Step.const invm))).mul (qjet ht).step
  have h' := ((Tjet ht).step.scale (minus (by norm_num : |(1:ℝ)| ≤ 1) invm)).mul (qstep ht)
  exact (h.sub h').mono (by norm_num) (by norm_num)

theorem ratio_step (ht : t ∈ Locate.right) : Step ratio t (10^10) (10^20) := by
  have h := wall_box ht
  have hq := (qjet h).step
  have hl : Step load t (10^6) (10^6) :=
    ((hq.sq.mul (kstep h)).add ((((qstep h).scale m_size).mul hq).mul (kjet h).step)).mono
      (by norm_num) (by norm_num)
  have hp : 0 < load t := (by norm_num : (0:ℝ)<1/2).trans_le (load_lower ht)
  have hi : |(load t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    linarith only [load_lower ht]
  obtain ⟨hu,hw⟩ := uw_step ht
  have ha := (Hstep h a0_size a1_size a2_size).mul (hw.add (uwjet h).2.step)
  have hb := (Hstep h a3_size a4_size a5_size).mul (hu.add (uwjet h).1.step)
  have he := ((nstep h).add ((hq.scale g_size).mul (kstep h))).add ((qstep h).mul (ha.sub hb))
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (he.neg.mul (hl.inv hp.ne' hi)).mono (by norm_num) (by norm_num)

theorem close {u v : ℝ} (hu : u ∈ Locate.right) (hv : v ∈ Locate.right) :
    |ratio u-ratio v| ≤ 1/10^65 := by
  have hd : |u-v| ≤ 1/10^85 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have hh := Step.dist (convex_Icc _ _) (fun _ ht => ratio_step ht) hu hv
  linarith only [hh,hd]

end
end Early77.Shift

/-! # The endpoint shift and its derivative after division by the level weight -/
namespace Early77
open Quartic77.Fixed Set Filter
open Shift (push ratio load_lower S_der)
open Low77 (load heightW heightW_der weight_pos weight_der)
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {F : ℝ}

private theorem level (h : Good F) : heightW (r F) = -weight F := by
  have he := weight_eq F h.Y_pos
  rw [h.kAt_Y] at he
  unfold heightW Y at *
  linarith only [he]

/-- Cauchy's mean value theorem cancels the small common power of Q
before estimating the displacement. -/
theorem Good.shift_mean (h : Good F) : ∃ t ∈ Locate.right, shift F = ratio t := by
  have hi : Icc (r F) (epX false) ⊆ Locate.right := Icc_subset_Icc h.right.1.le le_rfl
  have hp {s : ℝ} (hs : s ∈ Icc (r F) (epX false)) : 0 < Q s :=
    (by norm_num : (0:ℝ)<904/1000).trans (Locate.qr (hi hs)).1
  have hc : ContinuousOn S (Icc (r F) (epX false)) :=
    fun _ hs => (S_der (hp hs)).continuousAt.continuousWithinAt
  have hd : ContinuousOn heightW (Icc (r F) (epX false)) :=
    fun _ hs => (heightW_der (hp hs)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope S
    (fun t => (Q t)^(Chart.m-2:ℝ)*push t) h.right.2 hc
    (fun _ hs => S_der (hp (Ioo_subset_Icc_self hs))) heightW
    (fun t => (Q t)^(Chart.m-2:ℝ)*load t) hd
    (fun _ hs => heightW_der (hp (Ioo_subset_Icc_self hs)))
  have hx := Ioo_subset_Icc_self ht
  have hl : 0 < load t := (by norm_num : (0:ℝ)<1/2).trans_le (load_lower (hi hx))
  have hz : heightW (epX false) = 0 := by
    rw [heightW,show K (epX false) = 0 from EllipseRef77.epX_K false,mul_zero]
  rw [level h,hz] at he
  refine ⟨t,hi hx,?_⟩
  rw [shift,ratio,div_eq_div_iff (weight_pos F).ne' hl.ne']
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos (hp hx) (Chart.m-2)).ne'
  linear_combination he

theorem Good.shift_der (h : Good F) :
    HasDerivAt shift (Chart.m*(ratio (r F)-shift F)) F := by
  have hr := h.r_der
  have hh : 0 < Q (r F) := h.Y_pos
  have he : (fun t => heightW (r t)) =ᶠ[𝓝 F] (fun t => -weight t) :=
    h.eventually.mono fun _ ht => level ht
  have hw := weight_der F
  have hv := ((heightW_der hh).comp F hr).unique (hw.neg.congr_of_eventuallyEq he)
  have hu := (((S_der hh).comp F hr).sub_const (S (epX false))).div hw (weight_pos F).ne'
  have hl : 0 < load (r F) :=
    (by norm_num : (0:ℝ)<1/2).trans_le (load_lower (Ioo_subset_Icc_self h.right))
  apply hu.congr_deriv
  simp only [Function.comp_apply,ratio,shift]
  field_simp [(weight_pos F).ne',hl.ne']
  linear_combination push (r F) * hv

theorem Window.shift_diff (ht : Window F) : DifferentiableAt ℝ shift F :=
  ht.good.shift_der.differentiableAt

theorem Window.shift_err (ht : Window F) :
    |shift F + Low77.Fractions.sl + (Data.g:ℝ)/Ym| ≤ 1/10^51 := by
  obtain ⟨t,h,he⟩ := ht.good.shift_mean
  have hd := Shift.close h Shift.edge
  rw [Shift.edge_ratio,← he] at hd
  rw [show shift F + Low77.Fractions.sl + (Data.g:ℝ)/Ym =
    shift F - (-Low77.Fractions.sl - (Data.g:ℝ)/Ym) by ring]
  exact hd.trans (by norm_num)

theorem Window.shift_der_err (ht : Window F) : |deriv shift F| ≤ 1/10^9 := by
  obtain ⟨t,h,he⟩ := ht.good.shift_mean
  rw [ht.good.shift_der.deriv,he]
  exact (Late77.ArcSize.prod Late77.ArcSize.m_size
    (Shift.close (Ioo_subset_Icc_self ht.good.right) h)).trans (by norm_num)

end
end Early77

/-! # Uniform comparison of the earlier peak wall and its regular approximation -/
namespace Early77
noncomputable section
open Quartic77.Fixed Filter Late77.ArcSize
open Low77.Fractions (sl)
open scoped Topology
set_option autoImplicit false
variable {F : ℝ}

private theorem ljet (ht : Good F) : Jet l F 1 2 (10^8) :=
  ⟨(Sizes.idjet (Sizes.lmem ht)).val,deriv l,
    ⟨ht.l_bound,_,ht.l2_bound,ht.l_der2.hasDerivAt⟩,
    ht.eventually.mono fun _ hu => hu.l_der.differentiableAt.hasDerivAt⟩

private theorem qjet (ht : Good F) : Jet (fun u => B u / K u) (l F) (10^4) (10^7) (10^10) := by
  have hl := Sizes.lmem ht
  have hk : K (l F) < 0 := ht.contacts.left.2
  have hi : |(K (l F))⁻¹| ≤ 2 := by
    rw [abs_inv,abs_of_neg hk,←one_div,div_le_iff₀ (neg_pos.mpr hk)]
    linarith only [(Locate.kl ⟨ht.left.1.le,ht.left.2.le⟩).1]
  simp only [div_eq_mul_inv]
  exact ((Sizes.Bjet hl).mul ((Sizes.kjet hl).inv hk.ne hi)).mono (by norm_num) (by norm_num) (by norm_num)

private theorem walljet (ht : Good F) :
    Jet approxWall F ((10^9+10^4)+|sl|+|(Data.g:ℝ)/Ym|) (10^10) (10^32) := by
  have hc := ((part_jet (Sizes.lin ht)).add (qjet ht)).chain (ljet ht)
  have ha : Jet (fun _ => sl) F |sl| 0 0 := Jet.const le_rfl
  have hb : Jet (fun _ => (Data.g:ℝ)/Ym) F |(Data.g:ℝ)/Ym| 0 0 := Jet.const le_rfl
  exact ((hc.sub ha).sub hb).mono le_rfl (by norm_num) (by norm_num)

theorem Good.approxWall_diff (ht : Good F) : DifferentiableAt ℝ approxWall F :=
  (walljet ht).step.d_at
theorem Good.approxWall_der_diff (ht : Good F) : DifferentiableAt ℝ (deriv approxWall) F :=
  (walljet ht).d2_at
theorem Good.approxWall_bound (ht : Good F) : |deriv (deriv approxWall) F| ≤ 10^32 :=
  (walljet ht).second

theorem Window.approxWall_diff (ht : Window F) : DifferentiableAt ℝ approxWall F :=
  ht.good.approxWall_diff
theorem Window.approxWall_der_diff (ht : Window F) : DifferentiableAt ℝ (deriv approxWall) F :=
  ht.good.approxWall_der_diff
theorem Window.approxWall_bound (ht : Window F) : |deriv (deriv approxWall) F| ≤ 10^32 :=
  ht.good.approxWall_bound

theorem Good.wall_has (ht : Good F) :
    HasDerivAt wall (deriv approxWall F-(-regular (r F)*deriv r F)) F := by
  have he : wall =ᶠ[𝓝 F] fun t => approxWall t+sl+(Data.g:ℝ)/Ym-part (r t) :=
    ht.eventually.mono fun _ hu => hu.wall_regular
  exact ((((ht.approxWall_diff.hasDerivAt.add_const sl).add_const ((Data.g:ℝ)/Ym)).sub
    ht.part_has).congr_of_eventuallyEq he)

theorem Window.wall_diff (ht : Window F) : DifferentiableAt ℝ wall F := ht.good.wall_has.differentiableAt

theorem Window.wall_err (ht : Window F) : |wall F + shift F - approxWall F| ≤ 1/10^50 := by
  have hd := abs_le.mp ht.shift_err
  have hp := abs_le.mp ht.good.part_small
  rw [ht.good.wall_regular,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp.1,hp.2]

theorem Window.wall_der_err (ht : Window F) :
    |deriv wall F + deriv shift F - deriv approxWall F| ≤ 1/10^8 := by
  have hd := abs_le.mp ht.shift_der_err
  have hp := abs_le.mp ht.good.part_rate_small
  rw [ht.good.wall_has.deriv,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp.1,hp.2]

end
end Early77
