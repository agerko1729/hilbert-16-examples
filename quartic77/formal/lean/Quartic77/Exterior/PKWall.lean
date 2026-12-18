import Quartic77.Exterior.PKCommon

/-! # Variation of the endpoint factors -/
namespace Late77
noncomputable section
open Quartic77.Fixed Set Filter ArcSize
open scoped Topology
set_option autoImplicit false

namespace ArcSize
variable {f g : ℝ → ℝ} {l a b c d e u : ℝ}

theorem Step.d_at (h : Step f l a b) : DifferentiableAt ℝ f l :=
  h.der.choose_spec.2.differentiableAt

theorem Jet.d2_at (h : Jet f l a b c) : DifferentiableAt ℝ (deriv f) l := by
  obtain ⟨v,hv,hd⟩ := h.der
  exact hv.d_at.congr_of_eventuallyEq (hd.mono fun _ ht => ht.deriv)

theorem Step.chain (h : Step f (g l) a b) (k : Step g l d e) :
    Step (fun t => f (g t)) l a (b*e) := by
  obtain ⟨u,hu,hd⟩ := h.der
  obtain ⟨v,hv,kd⟩ := k.der
  exact ⟨h.val,_,prod hu hv,hd.comp l kd⟩

theorem Jet.chain (h : Jet f (g l) a b c) (k : Jet g l d e u) :
    Jet (fun t => f (g t)) l a (b*e) (c*e*e+b*u) := by
  obtain ⟨v,hv,hd⟩ := h.der
  obtain ⟨w,hw,kd⟩ := k.der
  refine ⟨h.val,_,(hv.chain k.step).mul hw,?_⟩
  filter_upwards [k.step.d_at.continuousAt.eventually hd,kd] with t ht kt
  exact ht.comp t kt

theorem Step.dist {x y : ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ t ∈ s, Step f t a b) (hx : x ∈ s) (hy : y ∈ s) :
    |f x-f y| ≤ b*|x-y| := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (h t ht).d_at.hasDerivAt.hasDerivWithinAt)
    (fun t ht => (h t ht).first) hs hy hx

end ArcSize
end
end Late77

/- Adapted from Quartic75.Exterior PKWallBase, PKWallSize, PKWallEq, PKWallSafe, PKWallMarkerJet, PKWall, PKReduction. -/

/-! # The part of the exterior wall between the contacts -/
namespace PK77
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Late77 (Q' K' Q_der K_der)
noncomputable section
set_option autoImplicit false

abbrev band := Icc (-34/100:ℝ) (-11/100)
variable {s l v w : ℝ}

theorem Q_both (hs : s ∈ band) : 8/10 ≤ Q s ∧ Q s ≤ 1 := by
  rw [Q,Contact.Q,Chart.Q_formula]
  constructor <;> nlinarith only [hs.1,hs.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem Qp (hs : s ∈ band) : 0 < Q s := lt_of_lt_of_le (by norm_num) (Q_both hs).1
theorem qsmall (hs : s ∈ band) : |Q' s| ≤ 1 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [hs.2],by linarith only [hs.1]⟩

theorem kslope (hs : s ∈ band) : 0 < K' s ∧ K' s ≤ 5 := by
  unfold K'
  have hl := mul_le_mul_of_nonneg_left hs.1 Contact.a_pos.le
  have hu := mul_le_mul_of_nonneg_left hs.2 Contact.a_pos.le
  exact ⟨by linarith only [hu,Contact.a_pos,Low77.b_range.1],
    by linarith only [hl,Low77.a_range.2,Low77.b_range.2]⟩

theorem ksmall (hs : s ∈ band) : |K' s| ≤ 5 := by
  rw [abs_of_pos (kslope hs).1]
  exact (kslope hs).2

theorem K_mono : MonotoneOn K band := by
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (K_der x).continuousAt.continuousWithinAt) ?_).monotoneOn
  intro x hx
  rw [(K_der x).deriv]
  exact (kslope (interior_subset hx)).1

theorem K_size (hs : s ∈ band) : |K s| ≤ 2 := by
  have h := K_mono (by norm_num : (-34/100:ℝ) ∈ band) hs hs.1
  have he : K (-34/100) = K 0 - 2*Contact.b*(34/100) - Contact.a*(34/100)^2 := by
    unfold K Contact.K Chart.K Aux.K Aux.U Aux.W Contact.a Contact.b
    ring
  rw [he] at h
  have h0 : 0 < K 0 := by
    have h := Low77.K_split 0
    change K 0 = _ at h
    rw [h]
    exact mul_pos (mul_pos Contact.a_pos (by linarith only [Low77.ep_left.2])) (by linarith only [Low77.ep_right.1])
  exact abs_le.mpr ⟨by linarith only [h,h0,Low77.a_range.2,Low77.b_range.2],
    by
      unfold K Contact.K Chart.K Aux.K
      have hp : 0 ≤ (Data.p:ℝ) := by linarith only [Chart.p_bounds.1]
      have hq : 0 ≤ (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
      linarith only [mul_nonneg hp (sq_nonneg (Aux.U s (-(Data.d:ℝ)))),
        mul_nonneg hq (sq_nonneg (Aux.W s (-(Data.d:ℝ))))]⟩

theorem Good.x_mem (ht : Good l) (i : Bool) : x i l ∈ band := by
  cases i
  · exact ⟨by linarith only [ht.left.1],by linarith only [ht.left.2]⟩
  · exact ⟨by linarith only [ht.right.1],by linarith only [ht.right.2]⟩

def Safe (l s : ℝ) := s ∈ band ∧ tau l/2 ≤ -K s

theorem Safe.seg (hv : Safe l v) (hw : Safe l w) (hs : s ∈ Icc v w) : Safe l s := by
  have hm : s ∈ band := ⟨hv.1.1.trans hs.1,hs.2.trans hw.1.2⟩
  exact ⟨hm,hw.2.trans (neg_le_neg (K_mono hm hw.1 hs.2))⟩

theorem Safe.useg (hv : Safe l v) (hw : Safe l w) (hs : s ∈ uIcc v w) : Safe l s := by
  rcases le_total v w with hl|hr
  · exact hv.seg hw (uIcc_of_le hl ▸ hs)
  · exact hw.seg hv (uIcc_of_ge hr ▸ hs)

theorem Safe.kn (ht : Safe l s) : K s < 0 := neg_pos.mp (lt_of_lt_of_le (half_pos (tau_pos _)) ht.2)

theorem Good.endpoint_safe (ht : Good l) (i : Bool) : Safe l (x i l) := by
  refine ⟨ht.x_mem i,?_⟩
  rw [← ht.k_end i]
  exact (half_le_self (tau_pos _).le).trans (ht.k_mem (ht.y_mem i)).1

theorem Good.wall_safe (ht : Good l) (hs : s ∈ uIcc (x false l) (x true l)) : Safe l s :=
  (ht.endpoint_safe false).useg (ht.endpoint_safe true) hs

end
end PK77

/-! # Weighted wall numerator and endpoint estimates on the exterior band -/
namespace PK77.WallSize
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Late77.ArcSize Filter
open Late77 (Q' K' Q_der K_der T' T_der omega omega_eq B num)
open ChordForm (wallU wallW E)
open Cap77.Form (t0_size t1_size t3_size t5_size)
open Late77.WallSize (invm g_size)
open scoped Topology
set_option autoImplicit false

variable {t : ℝ} (ht : t ∈ band)
include ht

theorem idjet : Jet (fun x => x) t 1 1 0 :=
  ⟨abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩, _,
    Step.const (by norm_num : |(1:ℝ)| ≤ 1),Eventually.of_forall hasDerivAt_id'⟩

theorem qstep : Step Q' t 1 2 := by
  exact ⟨qsmall ht,_,by norm_num,hasDerivAt_const_mul (-2:ℝ)⟩

theorem qjet : Jet Q t 1 1 2 :=
  ⟨by rw [abs_of_pos (Qp ht)]; exact (Q_both ht).2,Q',qstep ht,Eventually.of_forall Q_der⟩

theorem iqjet : Jet (fun z => (Q z)⁻¹) t 2 4 24 := by
  have hi : |(Q t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (Qp ht)),←one_div,div_le_iff₀ (Qp ht)]
    linarith only [(Q_both ht).1]
  exact ((qjet ht).inv (Qp ht).ne' hi).mono le_rfl (by norm_num) (by norm_num)

theorem kstep : Step K' t 5 10 := by
  have hd := ((hasDerivAt_const t Contact.b).sub
    ((hasDerivAt_id' t).const_mul Contact.a)).const_mul 2
  refine ⟨ksmall ht,_,?_,hd⟩
  rw [abs_le]
  constructor <;> linarith only [Contact.a_pos,Low77.a_range.2]

theorem kjet : Jet K t 2 5 10 :=
  ⟨K_size ht,K',kstep ht,Eventually.of_forall K_der⟩

theorem uwjet : Jet wallU t 1 1 0 ∧ Jet wallW t 1 1 0 := by
  have hp := Qp ht
  change 0 < 1-wallU t^2-wallW t^2 at hp
  have hu : |wallU t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [hp,sq_nonneg (wallW t)], by nlinarith only [hp,sq_nonneg (wallW t)]⟩
  have hw : |wallW t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [hp,sq_nonneg (wallU t)], by nlinarith only [hp,sq_nonneg (wallU t)]⟩
  exact ⟨⟨hu,_,Step.const (Cap77.Geom.cc.trans (by norm_num)),Eventually.of_forall ChordForm.wallU_deriv⟩,
    ⟨hw,_,Step.const (Cap77.Geom.ec.trans (by norm_num)),Eventually.of_forall ChordForm.wallW_deriv⟩⟩

theorem Tstep : Step T' t 54 156 := by
  have h := (idjet ht).step.sq
  have h3 := h.scale (prod (show |(3:ℝ)| ≤ 3 by norm_num) t3_size)
  have h5 := h.sq.scale (prod (show |(5:ℝ)| ≤ 5 by norm_num) t5_size)
  have he : T' = fun t => (Data.t1:ℝ)+3*Data.t3*t^2+5*Data.t5*(t^2)^2 := by
    funext t
    unfold T'
    ring
  rw [he]
  exact (((Step.const t1_size).add h3).add h5).mono (by norm_num) (by norm_num)

theorem Tjet : Jet Aux.T t 24 54 156 := by
  have h := (idjet ht).val
  have hp (n : ℕ) : |t^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have hh := plus (plus (plus t0_size (prod t1_size h)) (prod t3_size (hp 3))) (prod t5_size (hp 5))
  exact ⟨hh.trans (by norm_num),T',Tstep ht,Eventually.of_forall T_der⟩

private theorem quad {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Jet (fun t => a+b*Q t+c*Q t^2) t 18 18 48 :=
  (((Jet.const ha).add ((qjet ht).scale hb)).add ((qjet ht).sq.scale hc)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem A1jet : Jet (fun t => Aux.A1 (Q t)) t 18 18 48 := quad ht a0_size a1_size a2_size
theorem A2jet : Jet (fun t => Aux.A2 (Q t)) t 18 18 48 := quad ht a3_size a4_size a5_size

theorem Bjet : Jet B t 120 1000 10000 := by
  obtain ⟨hu,hw⟩ := uwjet ht
  have hE := ((A1jet ht).mul hw).sub ((A2jet ht).mul hu)
  have he : B = fun t => (E (Q t) (wallU t) (wallW t)-Chart.m⁻¹*Aux.T t)*(Q t)⁻¹ := by
    funext t
    unfold B
    rw [div_mul_eq_div_div,sub_div,mul_div_cancel_left₀ _ Chart.m_pos.ne']
    ring
  rw [he]
  exact ((hE.sub ((Tjet ht).scale invm)).mul (iqjet ht)).mono (by norm_num) (by norm_num) (by norm_num)

theorem omstep : Step omega t 100 200 := by
  rw [show omega = _ from funext omega_eq]
  obtain ⟨hu,hw⟩ := uwjet ht
  have hA := ((A1jet ht).step.mul (Step.const Cap77.Geom.ec)).sub
    ((A2jet ht).step.mul (Step.const Cap77.Geom.cc))
  have hB := (hw.step.scale a2_size).sub (hu.step.scale a5_size)
  have hC := ((qjet ht).step.scale (show |(1/2:ℝ)| ≤ 1/2 by norm_num)).mul hB
  exact ((hA.sub (hC.mul (qstep ht))).sub ((kstep ht).scale g_size)).mono (by norm_num) (by norm_num)

def radial (t : ℝ) := Late77.num t/(Chart.m*Q t^2)

theorem radstep : Step radial t (10^6) (10^7) := by
  have ha := (((omstep ht).scale m_size).sub (Tstep ht)).mul (qjet ht).step
  have hb := ((Tjet ht).step.scale m1).mul (qstep ht)
  have hm2 : |Chart.m^2| ≤ 3000^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) m_size 2
  have hc := ((qstep ht).scale (prod hm2 g_size)).mul (kjet ht).step
  have hh : Step Late77.num t (2*10^7) (10^8) :=
    ((ha.sub hb).sub hc).mono (by norm_num) (by norm_num)
  have he : radial = fun t => Chart.m⁻¹*Late77.num t*((Q t)⁻¹)^2 := by
    funext t
    unfold radial
    rw [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  rw [he]
  exact ((hh.scale invm).mul (iqjet ht).step.sq).mono (by norm_num) (by norm_num)

end
end PK77.WallSize

/-! # Wall correction when K is negative -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set MeasureTheory
open ChordForm (wallU wallW wallPsi primitive)
open Late77 (T_der K_der Q_der Q' K' T' R num omega B corrected)

variable {l t : ℝ}

private theorem psi_eq (t : ℝ) : wallPsi t =
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) := by
  have hq := (Q_der t).unique
    (ChordForm.Q_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  have hk := (K_der t).unique
    (ChordForm.K_deriv (ChordForm.wallU_deriv t) (ChordForm.wallW_deriv t))
  rw [hq,hk]
  rfl

private def adjust (t : ℝ) :=
  Aux.T t/(Chart.m*Q t*K t) - (Data.g:ℝ)*Chart.m/Q t

private theorem adjust_der (hq : 0 < Q t) (hk : K t < 0) :
    HasDerivAt adjust (wallPsi t-R t) t := by
  have hm := Chart.m_pos
  have hT := (T_der t).div (((Q_der t).const_mul Chart.m).mul (K_der t))
    (mul_ne_zero (mul_ne_zero hm.ne' hq.ne') hk.ne)
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*Chart.m)).div (Q_der t) hq.ne'
  apply (hT.sub hg).congr_deriv
  simp only [psi_eq,R,Late77.num,Pi.mul_apply]
  field_simp [show Late77.K t ≠ 0 from hk.ne,hk.ne]
  ring

theorem R_cont (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt R t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have h0 : Chart.m*Q t^2*K t ≠ 0 := mul_ne_zero (mul_ne_zero Chart.m_pos.ne' (pow_ne_zero _ hq.ne')) hk.ne
  unfold R Late77.num T' Q' omega Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

theorem corrected_cont (c : ℝ) (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt (corrected c) t := by
  have hr := R_cont hq hk
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne
  unfold corrected K' Q'
  fun_prop (disch := assumption)

private theorem psi_cont (hq : 0 < Q t) (hk : K t < 0) : ContinuousAt wallPsi t := by
  have hQ := (Q_der t).continuousAt
  have hK := (K_der t).continuousAt
  have hq' := hq.ne'
  have hk' := hk.ne
  have hd := mul_ne_zero hq' hk'
  rw [show wallPsi = fun t =>
    (omega t - Aux.T t*(Q' t/Q t+K' t/K t/Chart.m))/(Q t*K t) from funext psi_eq]
  unfold omega K' Q' Aux.T Aux.omega Aux.dQ Aux.dK Aux.A1 Aux.A2
    wallU wallW Aux.U Aux.W Aux.Q
  fun_prop (disch := assumption)

theorem Good.wall_pos (ht : Good l) (hh : t ∈ uIcc (x false l) (x true l)) :
    0 < Q t ∧ K t < 0 := ⟨Qp (ht.wall_safe hh).1,(ht.wall_safe hh).kn⟩

theorem Good.R_int (ht : Good l) : IntervalIntegrable R volume (x false l) (x true l) :=
  ContinuousOn.intervalIntegrable fun _ hh =>
    (R_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt

theorem Good.corrected_eq (ht : Good l) (c : ℝ) :
    (∫ t in x false l..x true l, corrected c t) = ∫ t in x false l..x true l, R t := by
  have hb : IntervalIntegrable (corrected c) volume (x false l) (x true l) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (corrected_cont c (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have hd (t : ℝ) (hh : t ∈ uIcc (x false l) (x true l)) :
      HasDerivAt (fun t => c*Chart.m*Contact.height t) (R t-corrected c t) t := by
    obtain ⟨hq,hk⟩ := ht.wall_pos hh
    have h := ((Q_der t).log hq.ne').add (((K_der t).log hk.ne).div_const Chart.m)
    apply (h.const_mul (c*Chart.m)).congr_deriv
    unfold corrected
    field_simp [Chart.m_pos.ne']
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ht.R_int.sub hb)
  rw [intervalIntegral.integral_sub ht.R_int hb,ht.contacts.hi,ht.contacts.lo,sub_self] at hi
  linarith only [hi]

private theorem marker (ht : Good l) (i : Bool) :
    J l (y i l)*B (x i l) = -tau l *
    (primitive (wallU (x i l)) (wallW (x i l)) - (Data.g:ℝ)*Chart.m/Q (x i l) - adjust (x i l)) := by
  have hk := ht.k_end i
  have hp := ht.endpoint_safe i
  change tau l/J l (y i l) = _ at hk
  rw [div_eq_iff (J_pos _ _).ne'] at hk
  rw [hk,B,adjust]
  change _ = _ * (ChordForm.E (Q (x i l)) _ _ /(Q (x i l)*K (x i l)) - _ - _)
  field_simp [(Qp hp.1).ne',hp.kn.ne,Chart.m_pos.ne']
  ring

theorem wall_eq (ht : Good l) :
    wall l = tau l*((∫ t in x false l..x true l, wallPsi t) +
      (primitive (wallU (x false l)) (wallW (x false l)) - (Data.g:ℝ)*Chart.m/Q (x false l)) -
      (primitive (wallU (x true l)) (wallW (x true l)) - (Data.g:ℝ)*Chart.m/Q (x true l))) := by
  have hp : IntervalIntegrable wallPsi volume (x false l) (x true l) :=
    ContinuousOn.intervalIntegrable fun _ hh =>
      (psi_cont (ht.wall_pos hh).1 (ht.wall_pos hh).2).continuousWithinAt
  have ha (t : ℝ) (hh : t ∈ uIcc (x false l) (x true l)) :=
    adjust_der (ht.wall_pos hh).1 (ht.wall_pos hh).2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt ha (hp.sub ht.R_int)
  rw [intervalIntegral.integral_sub hp ht.R_int] at hi
  rw [wall,marker ht false,marker ht true]
  linear_combination -tau l*hi



end
end PK77

/-! # Wall estimates after multiplication by tau -/
namespace PK77
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set MeasureTheory WallSize Late77.ArcSize
open Late77 (Q' K' R corrected)
set_option autoImplicit false

variable {l t a b : ℝ}

theorem R_eq : R t = radial t/K t := by rw [R,radial,div_mul_eq_div_div]

theorem Safe.ratio (ht : Safe l t) : |tau l/K t| ≤ 2 := by
  rw [abs_div,abs_of_pos (tau_pos _),abs_of_neg ht.kn,div_le_iff₀ (neg_pos.mpr ht.kn)]
  linarith only [ht.2]

theorem Safe.R_size (ht : Safe l t) : |tau l*R t| ≤ 2*10^6 := by
  rw [R_eq,show tau l*(radial t/K t) = (tau l/K t)*radial t by ring]
  exact prod ht.ratio (radstep ht.1).val

theorem Safe.corrected_size {c : ℝ} (ht : Safe l t) (hl : tau l ≤ 1)
    (hc : |c| ≤ 10) : |tau l*corrected c t| ≤ 10^7 := by
  have ha : |tau l| ≤ 1 := by rwa [abs_of_pos (tau_pos _)]
  have hA := prod ht.ratio (kstep ht.1).val
  have hB := prod (prod (prod ha m_size) (qstep ht.1).val) (iqjet ht.1).val
  rw [show tau l*corrected c t = tau l*R t-
    c*((tau l/K t)*K' t+tau l*Chart.m*Q' t*(Q t)⁻¹) by unfold corrected; ring]
  exact (minus ht.R_size (prod hc (plus hA hB))).trans (by norm_num)

theorem Safe.corrected_int (c : ℝ) (ha : Safe l a) (hb : Safe l b) :
    IntervalIntegrable (fun t => tau l*corrected c t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have hs := ha.useg hb ht
  exact ((corrected_cont c (Qp hs.1) hs.kn).const_mul _).continuousWithinAt

theorem Safe.corrected_bound {c : ℝ} (ha : Safe l a) (hb : Safe l b)
    (hl : tau l ≤ 1) (hc : |c| ≤ 10) :
    |∫ t in a..b, tau l*corrected c t| ≤ 10^7*|b-a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*corrected c t)
    (fun _ ht => (ha.useg hb (uIoc_subset_uIcc ht)).corrected_size hl hc)

end
end PK77

/-! # Derivatives of the marker at each moving contact -/
namespace PK77.Move
noncomputable section
open Quartic77.Fixed Filter WallSize Late77.ArcSize
open scoped Topology
set_option autoImplicit false
variable {l : ℝ}

theorem xvel (ht : Good l) (i : Bool) : Step (deriv (x i)) l 100 (10^10) :=
  ⟨ht.x_bound i,_,ht.x2_bound i,(ht.x_der2 i).hasDerivAt⟩

theorem xjet (ht : Good l) (i : Bool) : Jet (x i) l 1 100 (10^10) :=
  ⟨(idjet (ht.x_mem i)).val,deriv (x i),xvel ht i,
    ht.eventually.mono fun _ h => (h.x_der i).hasDerivAt⟩

def marker (i : Bool) (l : ℝ) := J l (y i l)

private def rate (i : Bool) (l : ℝ) :=
  Chart.m*(Late77.Q' (x i l)*deriv (x i) l*(Q (x i l))⁻¹ - bp l*(b l)⁻¹)

private theorem marker_eq (ht : Good l) (i : Bool) :
    marker i l = Real.exp (Chart.m*(Real.log (Q (x i l))-Real.log (b l))) := by
  unfold marker J JJ
  rw [←ht.marks i]; rfl

private theorem marker_d (ht : Good l) (i : Bool) :
    HasDerivAt (marker i) (marker i l*rate i l) l := by
  have he : marker i =ᶠ[𝓝 l] (fun u => Real.exp (Chart.m*(Real.log (Q (x i u))-Real.log (b u)))) :=
    ht.eventually.mono fun _ hu => marker_eq hu i
  have ha := ((Late77.Q_der (x i l)).comp l (ht.x_der i).hasDerivAt).log (ht.wall_data i).1.ne'
  have hb := (b_der l).log (b_pos_of_scale ht.scale).ne'
  apply ((((ha.sub hb).const_mul Chart.m).exp).congr_of_eventuallyEq he).congr_deriv
  rw [marker_eq ht i,rate]
  simp only [Pi.sub_apply,Function.comp_apply,div_eq_mul_inv,bp]

private theorem rate_step (ht : Good l) (i : Bool) : Step (rate i) l (10^6) (10^15) := by
  have hs := (xjet ht i).step
  have hq := (qstep (ht.x_mem i)).chain hs
  have hi := (iqjet (ht.x_mem i)).step.chain hs
  have hv := (hq.mul (xvel ht i)).mul hi
  have hh : Step bp l 1 1 := ⟨bp_size ht,_,bp_size ht,bp_der l⟩
  have hp := b_pos_of_scale ht.scale
  have hb : Step b l 1 1 :=
    ⟨by rw [abs_of_pos hp]; linarith only [ht.turn.2],_,bp_size ht,b_der l⟩
  have hr : |(b l)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    linarith only [ht.turn.1]
  have hm : |Chart.m| ≤ 2790 := by rw [abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2]
  exact ((hv.sub (hh.mul (hb.inv hp.ne' hr))).scale hm).mono (by norm_num) (by norm_num)

theorem markerjet (ht : Good l) (i : Bool) : Jet (marker i) l 1 (10^6) (10^16) := by
  have hv : |marker i l| ≤ 1 := (abs_of_pos (J_pos l (y i l))).le.trans (ht.J_le_one (ht.y_mem i))
  have hr := rate_step ht i
  have hs : Step (marker i) l 1 (10^6) :=
    ⟨hv,_,(prod hv hr.val).trans (by norm_num),marker_d ht i⟩
  exact ⟨hv,_,(hs.mul hr).mono (by norm_num) (by norm_num),
    ht.eventually.mono fun _ hu => marker_d hu i⟩

end
end PK77.Move

/-!
# Derivatives of the peak wall contribution

The integral can be split at a fixed point between the two contacts.
At either moving contact we replace τ/K by the negative of the marker
before differentiating the boundary contribution.
-/
namespace PK77
open Quartic77.Fixed Set Filter WallSize Late77.ArcSize MeasureTheory
open Late77 (R B Q_der K_der)
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "base" => (-1247/10000:ℝ)

private def part (i : Bool) (l : ℝ) := tau l*(∫ t in base..x i l, R t)
private def edge (i : Bool) (l : ℝ) := -Move.marker i l*radial (x i l)*deriv (x i) l

namespace Good
variable {l : ℝ} (ht : Good l)
include ht

private theorem boundjet (i : Bool) :
    Jet (fun t => J t (y i t)*B (x i t)) l 120 (10^9) (10^21) := by
  have hb := (Bjet (ht.x_mem i)).chain (Move.xjet ht i)
  exact ((Move.markerjet ht i).mul hb).mono (by norm_num) (by norm_num) (by norm_num)

private theorem edgestep (i : Bool) : Step (edge i) l (10^9) (10^17) := by
  have hh := (radstep (ht.x_mem i)).chain (Move.xjet ht i).step
  exact (((Move.markerjet ht i).step.neg.mul hh).mul (Move.xvel ht i)).mono (by norm_num) (by norm_num)

private theorem safe0 : Safe l base :=
  (ht.endpoint_safe false).seg (ht.endpoint_safe true)
    ⟨by linarith only [ht.left.2],by linarith only [ht.right.1]⟩

private theorem R_integrable (i : Bool) : IntervalIntegrable R volume base (x i l) := by
  apply ContinuousOn.intervalIntegrable
  intro t hh
  have hp := ht.safe0.useg (ht.endpoint_safe i) hh
  exact (R_cont (Qp hp.1) hp.kn).continuousWithinAt

private theorem part_size (i : Bool) : |part i l| ≤ 2*10^6 := by
  have hb : |∫ t in base..x i l, tau l*R t| ≤ 2*10^6*|x i l-base| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => tau l*R t)
      (fun _ hh => (ht.safe0.useg (ht.endpoint_safe i) (uIoc_subset_uIcc hh)).R_size)
  rw [intervalIntegral.integral_const_mul] at hb
  have hc := ht.x_mem i
  have hv : |x i l-base| ≤ 1 := abs_le.mpr ⟨by linarith only [hc.1],by linarith only [hc.2]⟩
  exact hb.trans (mul_le_of_le_one_right (by norm_num) hv)

private theorem part_d (i : Bool) : HasDerivAt (part i) (part i l+edge i l) l := by
  let E := {x : ℝ | 0 < Q x ∧ K x < 0}
  have hp : x i l ∈ E := ⟨(ht.wall_data i).1,(ht.wall_data i).2.1⟩
  have hE : IsOpen E := (isOpen_lt continuous_const
      (continuous_iff_continuousAt.mpr (fun t => (Q_der t).continuousAt))).inter
    (isOpen_lt (continuous_iff_continuousAt.mpr (fun t => (K_der t).continuousAt)) continuous_const)
  have he : ContinuousOn R E := fun _ h => (R_cont h.1 h.2).continuousWithinAt
  have hd := intervalIntegral.integral_hasDerivAt_right (ht.R_integrable i)
    (he.stronglyMeasurableAtFilter hE _ hp) (R_cont hp.1 hp.2)
  have hz : tau l*R (x i l) = -Move.marker i l*radial (x i l) := by
    have hk := ht.k_end i
    rw [k,div_eq_iff (J_pos _ _).ne'] at hk
    rw [hk,R_eq,Move.marker]
    field_simp [hp.2.ne]
  apply ((Real.hasDerivAt_exp l).mul (hd.comp l (ht.x_der i).hasDerivAt)).congr_deriv
  change _ + tau l*(R (x i l)*deriv (x i) l) = _
  rw [← mul_assoc,hz]
  rfl

private theorem partjet (i : Bool) : Jet (part i) l (2*10^6) (10^10) (10^18) := by
  have hg := ht.edgestep i
  have hf : Step (part i) l (2*10^6) (10^10) :=
    ⟨ht.part_size i,_,(plus (ht.part_size i) hg.val).trans (by norm_num),ht.part_d i⟩
  exact ⟨ht.part_size i,_,(hf.add hg).mono (by norm_num) (by norm_num),
    ht.eventually.mono fun _ h => h.part_d i⟩

private theorem wall_sum :
    wall l = part true l - part false l + J l (y true l)*B (x true l)-J l (y false l)*B (x false l) := by
  unfold wall part
  have he := intervalIntegral.integral_add_adjacent_intervals (ht.R_integrable false) ht.R_int
  rw [← he]
  ring

private theorem wjet : Jet wall l (10^7) (10^11) (10^34) := by
  have h := (((ht.partjet true).sub (ht.partjet false)).add (ht.boundjet true)).sub (ht.boundjet false)
  have he : wall =ᶠ[𝓝 l] (fun t => part true t - part false t +
      J t (y true t)*B (x true t)-J t (y false t)*B (x false t)) :=
    ht.eventually.mono fun _ h => h.wall_sum
  obtain ⟨g,hg,hd⟩ := h.der
  refine ⟨?_,g,hg.mono (by norm_num) (by norm_num),?_⟩
  · rw [ht.wall_sum]
    exact h.val.trans (by norm_num)
  · filter_upwards [hd,he.eventuallyEq_nhds] with t h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂

theorem wall_der : DifferentiableAt ℝ wall l := ht.wjet.step.d_at
theorem wall_der2 : DifferentiableAt ℝ (deriv wall) l := ht.wjet.d2_at
theorem wall_bound : |deriv (deriv wall) l| ≤ 10^34 := ht.wjet.second


end Good
end
end PK77

/-! # The exact nominal periods on the two peaks -/
namespace PK77
noncomputable section
open Peak77.Nominal (test lower upper uD uD_cont prim_diff)
set_option autoImplicit false

theorem N_eq (full : Bool) {l : ℝ} (ht : Good l) :
    N full l = arc full l + (if full then 0 else wall l) := by
  unfold N test h
  simp only [sub_sub_cancel]
  rw [ht.turns.eq,ht.contacts.eq]
  cases full
  · simp only [Bool.false_eq_true,if_false,arc,lower,ht.whole_eq,ht.patch_eq,wall_eq ht]
    have ha := ht.turns.pos
    have hb := ht.turns.pos.trans ht.turns.order
    have hl := ht.contacts.left.1
    have hr := ht.contacts.right.1
    rw [prim_diff (uD_cont (F l)) ha hb,prim_diff (uD_cont (F l)) hr hb,
      prim_diff (uD_cont (F l)) ha hl,prim_diff (uD_cont (F l)) hl hr]
    unfold Peak77.Nominal.wallBase Peak77.Nominal.base
    simp only [Peak77.Nominal.Q,Q,Quartic77.Fixed.Dyadic.Contact.Q,Quartic77.Fixed.Chart.Q,
      Quartic77.Fixed.Dyadic.ChordForm.wallU,Quartic77.Fixed.Dyadic.ChordForm.wallW]
    ring
  · simp only [if_true,arc,upper,add_zero,ht.whole_eq]
    ring


end
end PK77
