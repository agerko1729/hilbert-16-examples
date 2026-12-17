import Quartic75.Late.LLWallPanel
import Quartic75.Late.LLArcJet
import Quartic75.Deep.DPContactSlope
import Quartic75.Deep.DPWallEq
import Quartic75.Flow.LMForm

/-! # Uniform bounds independent of the small ellipse values -/
namespace DeepChord.WallSize
noncomputable section
open Quartic75 Dyadic Set LateChord.ArcSize Filter
open ChordForm (wallU wallW E)
open Cap75.Form (t0_size t1_size t3_size t5_size)
open scoped Topology
set_option autoImplicit false

abbrev band := Icc (-117/1000:ℝ) (541/1000)
variable {t : ℝ} (ht : t ∈ band)

theorem invm : |Chart.m⁻¹| ≤ 1/500 := by
  rw [←one_div,abs_of_pos (one_div_pos.mpr Chart.m_pos)]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Chart.m_bounds.1])

theorem g_size : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size

include ht

theorem idjet : Jet (fun x => x) t 1 1 0 :=
  ⟨abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩, _,
    Step.const (by norm_num : |(1:ℝ)| ≤ 1),Eventually.of_forall hasDerivAt_id'⟩

theorem qstep : Step Q' t 2 2 := by
  exact ⟨Wall.qsmall ht,_,by norm_num,hasDerivAt_const_mul (-2:ℝ)⟩

theorem qjet : Jet Q t 1 2 2 :=
  ⟨by rw [abs_of_pos (Wall.Qp ht)]; exact (Q_both ht).2,Q',qstep ht,Eventually.of_forall Q_der⟩

theorem iqjet : Jet (fun z => (Q z)⁻¹) t 2 8 72 := by
  have hi : |(Q t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr (Wall.Qp ht)),←one_div,div_le_iff₀ (Wall.Qp ht)]
    linarith only [(Q_both ht).1]
  exact ((qjet ht).inv (Wall.Qp ht).ne' hi).mono le_rfl (by norm_num) (by norm_num)

theorem kstep : Step K' t 5 10 := by
  have hd := ((hasDerivAt_const t Contact.b).sub
    ((hasDerivAt_id' t).const_mul Contact.a)).const_mul 2
  refine ⟨Wall.ksmall ht,_,?_,hd⟩
  rw [abs_le]
  constructor <;> linarith only [Contact.a_pos,MidChord.Wall.a_bound]

theorem kjet (hk : 0 < K t) : Jet K t 1 5 10 :=
  ⟨by rw [abs_of_pos hk]; exact Chart.K_upper _ _,K',kstep ht,Eventually.of_forall K_der⟩

theorem uwjet : Jet wallU t 1 1 0 ∧ Jet wallW t 1 1 0 := by
  have hp := Wall.Qp ht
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
    Jet (fun t => a+b*Q t+c*Q t^2) t 18 36 84 :=
  (((Jet.const ha).add ((qjet ht).scale hb)).add ((qjet ht).sq.scale hc)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem A1jet : Jet (fun t => Aux.A1 (Q t)) t 18 36 84 := quad ht a0_size a1_size a2_size
theorem A2jet : Jet (fun t => Aux.A2 (Q t)) t 18 36 84 := quad ht a3_size a4_size a5_size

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

theorem omstep : Step omega t 100 500 := by
  rw [show omega = _ from funext LateChord.omega_eq]
  obtain ⟨hu,hw⟩ := uwjet ht
  have hA := ((A1jet ht).step.mul (Step.const Cap75.Geom.ec)).sub
    ((A2jet ht).step.mul (Step.const Cap75.Geom.cc))
  have hB := (hw.step.scale a2_size).sub (hu.step.scale a5_size)
  have hC := ((qjet ht).step.scale (show |(1/2:ℝ)| ≤ 1/2 by norm_num)).mul hB
  exact ((hA.sub (hC.mul (qstep ht))).sub ((kstep ht).scale g_size)).mono (by norm_num) (by norm_num)

def radial (t : ℝ) := num t/(Chart.m*Q t^2)

theorem radstep (hk : 0 < K t) : Step radial t (10^6) (10^7) := by
  have ha := (((omstep ht).scale m_size).sub (Tstep ht)).mul (qjet ht).step
  have hb := ((Tjet ht).step.scale m1).mul (qstep ht)
  have hm2 : |Chart.m^2| ≤ 1000^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) m_size 2
  have hc := ((qstep ht).scale (prod hm2 g_size)).mul (kjet ht hk).step
  have hh : Step num t (14*10^6) (10^8) :=
    ((ha.sub hb).sub hc).mono (by norm_num) (by norm_num)
  have he : radial = fun t => Chart.m⁻¹*num t*((Q t)⁻¹)^2 := by
    funext t
    unfold radial
    rw [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  rw [he]
  exact ((hh.scale invm).mul (iqjet ht).step.sq).mono (by norm_num) (by norm_num)

end
end DeepChord.WallSize
