import Quartic77.Early.Contacts
import Quartic77.Exterior.PKWall

/- Adapted from Quartic75.Exterior PESizes, PEContactBounds. -/


/-! # Weighted wall numerator and endpoint estimates on the earlier peak band -/
namespace Early77.Sizes
noncomputable section
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set Late77.ArcSize Filter
open Late77 (Q' K' Q_der K_der T' T_der omega omega_eq B num)
open ChordForm (wallU wallW E)
open Cap77.Form (t0_size t1_size t3_size t5_size)
open Late77.WallSize (invm g_size)
open scoped Topology
set_option autoImplicit false

abbrev band := Icc (-94/100:ℝ) (-11/100)

theorem lmem {F : ℝ} (ht : Good F) : l F ∈ band :=
  ⟨ht.left.1.le,by linarith only [ht.left.2]⟩

theorem rmem {F : ℝ} (ht : Good F) : r F ∈ band :=
  ⟨by linarith only [ht.right.1,Low77.ep_left.1],by linarith only [ht.right.2,Low77.ep_left.2]⟩

theorem epmem : epX false ∈ band :=
  ⟨by linarith only [Low77.ep_left.1],by linarith only [Low77.ep_left.2]⟩

variable {t : ℝ} (ht : t ∈ band)
include ht

theorem Q_both : 1/30 ≤ Q t ∧ Q t ≤ 1 := by
  rw [Low77.Q_eq]
  change 1/30 ≤ 1-d^2-t^2 ∧ 1-d^2-t^2 ≤ 1
  constructor <;> nlinarith only [ht.1,ht.2,Peak77.d_bounds.1,Peak77.d_bounds.2]

theorem Qp : 0 < Q t := lt_of_lt_of_le (by norm_num) (Q_both ht).1

theorem qsmall : |Q' t| ≤ 2 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem ksmall : |K' t| ≤ 9 := by
  have h := Locate.kp_size (u:=t) (by linarith only [ht.1]) (by linarith only [ht.2])
  exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩

theorem K_size : |K t| ≤ 6 := by
  rw [Low77.K_split]
  have h₁ : |t-epX false| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ht.1,Low77.ep_left.2],by linarith only [ht.2,Low77.ep_left.1]⟩
  have h₂ : |epX true-t| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [ht.2,Low77.ep_right.1],by linarith only [ht.1,Low77.ep_right.2]⟩
  exact (prod (prod ((abs_of_pos Contact.a_pos).le.trans (show Contact.a ≤ 3 by linarith only [Low77.a_range.2])) h₁) h₂).trans (by norm_num)

theorem idjet : Jet (fun x => x) t 1 1 0 :=
  ⟨abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩, _,
    Step.const (by norm_num : |(1:ℝ)| ≤ 1),Eventually.of_forall hasDerivAt_id'⟩

theorem qstep : Step Q' t 2 2 := by
  exact ⟨qsmall ht,_,by norm_num,hasDerivAt_const_mul (-2:ℝ)⟩

theorem qjet : Jet Q t 1 2 2 :=
  ⟨by rw [abs_of_pos (Qp ht)]; exact (Q_both ht).2,Q',qstep ht,Eventually.of_forall Q_der⟩

theorem iqjet : Jet (fun z => (Q z)⁻¹) t 30 1800 300000 := by
  have hi : |(Q t)⁻¹| ≤ 30 := by
    rw [abs_of_pos (inv_pos.mpr (Qp ht)),←one_div,div_le_iff₀ (Qp ht)]
    linarith only [(Q_both ht).1]
  exact ((qjet ht).inv (Qp ht).ne' hi).mono le_rfl (by norm_num) (by norm_num)

theorem kstep : Step K' t 9 10 := by
  have hd := ((hasDerivAt_const t Contact.b).sub
    ((hasDerivAt_id' t).const_mul Contact.a)).const_mul 2
  refine ⟨ksmall ht,_,?_,hd⟩
  rw [abs_le]
  constructor <;> linarith only [Contact.a_pos,(show Contact.a ≤ 3 by linarith only [Low77.a_range.2])]

theorem kjet : Jet K t 6 9 10 :=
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
    Jet (fun t => a+b*Q t+c*Q t^2) t 18 36 100 :=
  (((Jet.const ha).add ((qjet ht).scale hb)).add ((qjet ht).sq.scale hc)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem A1jet : Jet (fun t => Aux.A1 (Q t)) t 18 36 100 := quad ht a0_size a1_size a2_size
theorem A2jet : Jet (fun t => Aux.A2 (Q t)) t 18 36 100 := quad ht a3_size a4_size a5_size

theorem Bjet : Jet B t 3000 (10^6) (10^8) := by
  obtain ⟨hu,hw⟩ := uwjet ht
  have hE := ((A1jet ht).mul hw).sub ((A2jet ht).mul hu)
  have he : B = fun t => (E (Q t) (wallU t) (wallW t)-Chart.m⁻¹*Aux.T t)*(Q t)⁻¹ := by
    funext t
    unfold B
    rw [div_mul_eq_div_div,sub_div,mul_div_cancel_left₀ _ Chart.m_pos.ne']
    ring
  rw [he]
  exact ((hE.sub ((Tjet ht).scale invm)).mul (iqjet ht)).mono (by norm_num) (by norm_num) (by norm_num)

end
end Early77.Sizes

/-! # Acceleration bounds for both moving pairs -/
namespace Early77
noncomputable section
open Quartic77.Fixed Filter Late77.ArcSize
open scoped Topology
open PK77.Move (gap det)
open PK77 (den)
set_option autoImplicit false
variable {F u : ℝ}
local notation "m" => Chart.m

namespace Sizes
private theorem accel {v n D : ℝ → ℝ} (hv : DifferentiableAt ℝ v F) (hs : |deriv v F| ≤ 2)
    (he : deriv v =ᶠ[𝓝 F] fun z => n (v z)/D (v z)) (hp : 1 ≤ |D (v F)|)
    (hn : Step n (v F) (10^5) (10^5)) (hd : Step D (v F) (10^5) (10^5)) :
    DifferentiableAt ℝ (deriv v) F ∧ |deriv (deriv v) F| ≤ 10^8 := by
  have hne := abs_pos.mp (lt_of_lt_of_le zero_lt_one hp)
  have h1 := hn.d_at.hasDerivAt.comp F hv.hasDerivAt
  have h2 := hd.d_at.hasDerivAt.comp F hv.hasDerivAt
  have h3 := (h1.div h2 hne).congr_of_eventuallyEq he
  refine ⟨h3.differentiableAt,?_⟩
  have hc : (fun z => deriv v z * D (v z)) =ᶠ[𝓝 F] (fun z => n (v z)) := by
    filter_upwards [he,h2.continuousAt.eventually_ne hne] with z hx hy
    exact (eq_div_iff hy).mp hx
  have h4 := (h3.differentiableAt.hasDerivAt.mul h2).unique (h1.congr_of_eventuallyEq hc)
  have h5 : deriv (deriv v) F * D (v F) = deriv n (v F)*deriv v F -
      deriv v F*(deriv D (v F)*deriv v F) := by
    dsimp only [Function.comp_apply] at h4
    linarith only [h4]
  have h6 := Late77.Wall.bs (prod hn.first hs) (prod hs (prod hd.first hs))
  rw [← h5,abs_mul] at h6
  linarith only [h6,mul_le_mul_of_nonneg_left hp (abs_nonneg (deriv (deriv v) F))]

private theorem turns (hu : 0 ≤ u) (hv : u < A) :
    Step (fun z => m*gap z*z) u (10^5) (10^5) ∧ Step det u (10^5) (10^5) := by
  have hx : Step (fun z => z) u 1 1 :=
    ⟨(abs_of_nonneg hu).le.trans (hv.trans Locate.crest.2).le,1,by norm_num,hasDerivAt_id' u⟩
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak77.Coords.q_pos]; linarith only [Peak77.q_bounds.2]
  have hh : |gap u| ≤ 13 := by
    rw [abs_of_pos (Locate.pos_gap hv),Locate.gap_eq]
    linarith only [mul_le_mul_of_nonneg_left (show A-u ≤ 1 by linarith only [hu,Locate.crest.2])
      Peak77.Coords.q_pos.le,Peak77.q_bounds.2]
  have hj : Step gap u 13 13 := ⟨hh,-q,by rwa [abs_neg],PK77.Move.gap_der _⟩
  have hk := hj.scale m_size
  exact ⟨(hk.mul hx).mono (by norm_num) (by norm_num),
    (hk.sub (hx.scale hq)).mono (by norm_num) (by norm_num)⟩

private theorem walls (hu : u ∈ band) :
    Step (fun z => m*Q z*K z) u (10^5) (10^5) ∧ Step den u (10^5) (10^5) := by
  have hq := (qjet hu).step
  have hk := (kjet hu).step
  have h1 := (hq.scale m_size).mul hk
  have h2 := (hq.mul (kstep hu)).add ((hk.scale m_size).mul (qstep hu))
  exact ⟨h1.mono (by norm_num) (by norm_num),h2.mono (by norm_num) (by norm_num)⟩

end Sizes

namespace Good
variable (ht : Good F)
include ht

private theorem a_est : DifferentiableAt ℝ (deriv a) F ∧ |deriv (deriv a) F| ≤ 10^8 := by
  have hh := Sizes.turns (Locate.pos_a ht).le (ht.turns.order.trans ht.crest.2)
  have hp : 1 ≤ |det (a F)| := (Locate.a_lower ht).1.trans (le_abs_self _)
  exact Sizes.accel ht.a_der.differentiableAt ht.a_bound
    (ht.eventually.mono fun _ hs => hs.a_der.deriv) hp hh.1 hh.2

theorem a_der2 : DifferentiableAt ℝ (deriv a) F := ht.a_est.1
theorem a2_bound : |deriv (deriv a) F| ≤ 10^8 := ht.a_est.2

private theorem b_est : DifferentiableAt ℝ (deriv b) F ∧ |deriv (deriv b) F| ≤ 10^8 := by
  have hh := Sizes.turns (Locate.pos_b ht).le ht.crest.2
  have hp : 1 ≤ |det (b F)| := by linarith only [Locate.b_upper ht,neg_le_abs (det (b F))]
  exact Sizes.accel ht.b_der.differentiableAt (ht.b_bound.trans (by norm_num))
    (ht.eventually.mono fun _ hs => hs.b_der.deriv) hp hh.1 hh.2

theorem b_der2 : DifferentiableAt ℝ (deriv b) F := ht.b_est.1
theorem b2_bound : |deriv (deriv b) F| ≤ 10^8 := ht.b_est.2

private theorem l_est : DifferentiableAt ℝ (deriv l) F ∧ |deriv (deriv l) F| ≤ 10^8 := by
  have hh := Sizes.walls (Sizes.lmem ht)
  have hp : 1 ≤ |den (l F)| := by linarith only [(Locate.l_upper ht).1,neg_le_abs (den (l F))]
  exact Sizes.accel ht.l_der.differentiableAt ht.l_bound
    (ht.eventually.mono fun _ hs => hs.l_der.deriv) hp hh.1 hh.2

theorem l_der2 : DifferentiableAt ℝ (deriv l) F := ht.l_est.1
theorem l2_bound : |deriv (deriv l) F| ≤ 10^8 := ht.l_est.2

private theorem r_est : DifferentiableAt ℝ (deriv r) F ∧ |deriv (deriv r) F| ≤ 10^8 := by
  have hh := Sizes.walls (Sizes.rmem ht)
  have hp : 1 ≤ |den (r F)| := (Locate.r_lower ht).trans (le_abs_self _)
  exact Sizes.accel ht.r_der.differentiableAt (ht.r_bound.trans (by norm_num))
    (ht.eventually.mono fun _ hs => hs.r_der.deriv) hp hh.1 hh.2

theorem r_der2 : DifferentiableAt ℝ (deriv r) F := ht.r_est.1
theorem r2_bound : |deriv (deriv r) F| ≤ 10^8 := ht.r_est.2

end Good
end
end Early77
