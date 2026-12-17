import Quartic75.Exterior.PEContactDeriv
import Quartic75.Late.LLWallSize

/-! # Weighted wall numerator and endpoint estimates on the earlier peak band -/
namespace PeakEarly.Sizes
noncomputable section
open Quartic75 Dyadic Set LateChord.ArcSize Filter
open LateChord (Q' K' Q_der K_der T' T_der omega omega_eq B num)
open ChordForm (wallU wallW E)
open Cap75.Form (t0_size t1_size t3_size t5_size)
open LateChord.WallSize (invm g_size)
open scoped Topology
set_option autoImplicit false

abbrev band := Icc (-91/100:ℝ) (-11/100)

theorem lmem {F : ℝ} (ht : Good F) : l F ∈ band :=
  ⟨ht.left.1.le,by linarith only [ht.left.2]⟩

theorem rmem {F : ℝ} (ht : Good F) : r F ∈ band :=
  ⟨by linarith only [ht.right.1,LowChord.ep_left.1],by linarith only [ht.right.2,LowChord.ep_left.2]⟩

theorem epmem : epX false ∈ band :=
  ⟨by linarith only [LowChord.ep_left.1],by linarith only [LowChord.ep_left.2]⟩

variable {t : ℝ} (ht : t ∈ band)
include ht

theorem Q_both : 1/10 ≤ Q t ∧ Q t ≤ 1 := by
  rw [LowChord.Q_eq]
  change 1/10 ≤ 1-d^2-t^2 ∧ 1-d^2-t^2 ≤ 1
  constructor <;> nlinarith only [ht.1,ht.2,Peak75.d_bounds.1,Peak75.d_bounds.2]

theorem Qp : 0 < Q t := lt_of_lt_of_le (by norm_num) (Q_both ht).1

theorem qsmall : |Q' t| ≤ 2 := by
  unfold Q'
  exact abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

theorem ksmall : |K' t| ≤ 9 := by
  have h := Locate.kp_size (u:=t) (by linarith only [ht.1]) (by linarith only [ht.2])
  exact abs_le.mpr ⟨by linarith only [h.1],h.2⟩

theorem K_size : |K t| ≤ 6 := by
  rw [LowChord.K_split]
  have h₁ : |t-epX false| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ht.1,LowChord.ep_left.2],by linarith only [ht.2,LowChord.ep_left.1]⟩
  have h₂ : |epX true-t| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [ht.2,LowChord.ep_right.1],by linarith only [ht.1,LowChord.ep_right.2]⟩
  exact (prod (prod ((abs_of_pos Contact.a_pos).le.trans MidChord.Wall.a_bound) h₁) h₂).trans (by norm_num)

theorem idjet : Jet (fun x => x) t 1 1 0 :=
  ⟨abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩, _,
    Step.const (by norm_num : |(1:ℝ)| ≤ 1),Eventually.of_forall hasDerivAt_id'⟩

theorem qstep : Step Q' t 2 2 := by
  exact ⟨qsmall ht,_,by norm_num,hasDerivAt_const_mul (-2:ℝ)⟩

theorem qjet : Jet Q t 1 2 2 :=
  ⟨by rw [abs_of_pos (Qp ht)]; exact (Q_both ht).2,Q',qstep ht,Eventually.of_forall Q_der⟩

theorem iqjet : Jet (fun z => (Q z)⁻¹) t 10 200 10000 := by
  have hi : |(Q t)⁻¹| ≤ 10 := by
    rw [abs_of_pos (inv_pos.mpr (Qp ht)),←one_div,div_le_iff₀ (Qp ht)]
    linarith only [(Q_both ht).1]
  exact ((qjet ht).inv (Qp ht).ne' hi).mono le_rfl (by norm_num) (by norm_num)

theorem kstep : Step K' t 9 10 := by
  have hd := ((hasDerivAt_const t Contact.b).sub
    ((hasDerivAt_id' t).const_mul Contact.a)).const_mul 2
  refine ⟨ksmall ht,_,?_,hd⟩
  rw [abs_le]
  constructor <;> linarith only [Contact.a_pos,MidChord.Wall.a_bound]

theorem kjet : Jet K t 6 9 10 :=
  ⟨K_size ht,K',kstep ht,Eventually.of_forall K_der⟩

theorem uwjet : Jet wallU t 1 1 0 ∧ Jet wallW t 1 1 0 := by
  have hp := Qp ht
  change 0 < 1-wallU t^2-wallW t^2 at hp
  have hu : |wallU t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [hp,sq_nonneg (wallW t)], by nlinarith only [hp,sq_nonneg (wallW t)]⟩
  have hw : |wallW t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith only [hp,sq_nonneg (wallU t)], by nlinarith only [hp,sq_nonneg (wallU t)]⟩
  exact ⟨⟨hu,_,Step.const (Cap75.Geom.cc.trans (by norm_num)),Eventually.of_forall ChordForm.wallU_deriv⟩,
    ⟨hw,_,Step.const (Cap75.Geom.ec.trans (by norm_num)),Eventually.of_forall ChordForm.wallW_deriv⟩⟩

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

theorem Bjet : Jet B t 1000 (10^5) (10^7) := by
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
end PeakEarly.Sizes
