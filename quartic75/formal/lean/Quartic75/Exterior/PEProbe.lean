import Quartic75.Exterior.PEContactSlope
import Quartic75.Exterior.PKProbeHeight

/-! # The earlier peaks parametrized by the abscissa of their left contact -/
namespace PeakEarly.Cert
open Quartic75 Set Dyadic
open MidChord.Poly.Model (val)
open LowChord.Bounds
open PKChord.Cert (lit litF ki kiF logF logOK fi slot)
set_option autoImplicit false
set_option maxRecDepth 8192

structure Probe (l0 a0 u v : ℤ) : Prop where
  left : slot (lit l0) (-91) (-50) 100
  turn : slot (lit a0) 1 10 10
  gap : slot (subI (QI (lit l0)) (lit a0)) 0 1 1
  hz : logOK (QI (lit l0)) u
  hk : logOK (ki (lit l0)).neg v
  scale : slot (fi u v) (-217) (-45) 100

noncomputable section
variable {l0 a0 u v : ℤ}

theorem interval_window {F : ℝ} (hF : -217/100 < F ∧ F < -45/100) : Window F := by
  have hl := (show LowChord.LogOK 112 112 1000 (-220) (-218) 100 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  have hr := (show LowChord.LogOK 65 65 100 (-44) (-42) 100 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at hl hr
  exact ⟨(Real.log_le_iff_le_exp (by positivity)).mp (by linarith only [hl.2,hF.1]),
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith only [hr.1,hF.2])⟩

theorem launch {F : ℝ} (hf : -217/100 < F ∧ F < -45/100) :
    h F ∈ Peak75.Scalar.launch false ∧ 15/100 < h F := by
  change (5/10^6 < Peak75.F0-F ∧ Peak75.F0-F < 22/10-1/10^6) ∧ 15/100 < Peak75.F0-F
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [Peak75.F0_bounds.1,Peak75.F0_bounds.2,hf.1,hf.2]

namespace Probe
variable (P : Probe l0 a0 u v)
include P

theorem range : -217/100 < Contact.height (val l0) ∧ Contact.height (val l0) < -45/100 := by
  have ht := (logF (QF (litF l0)) P.hz).add
    ((logF (kiF l0).neg P.hk).div mF (by decide +kernel))
  rw [Real.log_neg_eq_log] at ht
  have he := P.scale.bounds ht
  push_cast at he
  exact he

theorem win : Window (Contact.height (val l0)) := interval_window P.range

theorem point : val l0 ∈ Locate.left := by
  have hl := P.left.bounds (litF l0)
  push_cast at hl
  exact ⟨hl.1.le,by linarith only [hl.2]⟩

theorem left_eq : l (Contact.height (val l0)) = val l0 := by
  have hh := P.win.good
  have hq := Locate.ql P.point
  have hk := Locate.kl P.point
  have hr : val l0 < r (Contact.height (val l0)) := by
    linarith only [hh.right.1,LowChord.ep_left.1,P.point.2]
  exact ((hh.contacts.root (by linarith only [P.point.2])
    ⟨by linarith only [hq.1],by linarith only [hk.1]⟩ rfl).resolve_right hr.ne).symm

theorem turn_le : 1/10 ≤ val a0 ∧ val a0 ≤ Z (Contact.height (val l0)) := by
  rw [Z,P.left_eq]
  have ht := (P.turn.bounds (litF a0)).1
  have ha := (P.gap.bounds ((QF (litF l0)).sub (litF a0))).1
  push_cast at ht ha
  exact ⟨ht.le,by linarith only [ha]⟩

end Probe

private theorem rate {t : ℝ} (ht : t ∈ Locate.left) :
    DifferentiableAt ℝ Contact.height t ∧ 0 < deriv Contact.height t ∧ deriv Contact.height t ≤ 25 := by
  obtain ⟨hl,hr⟩ := Locate.ql ht
  have hp : 0 < Q t := lt_trans (by norm_num) hl
  have hk := (Locate.kl ht).1
  have hn : K t < 0 := by linarith only [hk]
  have hK := Locate.kp_size (u:=t) (by linarith only [ht.1]) (by linarith only [ht.2])
  have hd : HasDerivAt Contact.height (Q' t/Q t + K' t/K t/Chart.m) t :=
    ((LateChord.Wall.qd t).log hp.ne').add (((LateChord.Wall.kd t).log hn.ne).div_const Chart.m)
  have h1 : 1 ≤ Q' t/Q t := by rw [le_div_iff₀ hp,Q']; linarith only [ht.2,hr]
  have h2 : Q' t/Q t ≤ 20 := by rw [div_le_iff₀ hp,Q']; linarith only [ht.1,hl]
  have h3 : -9 ≤ K' t/K t := (le_div_iff_of_neg hn).mpr (by linarith only [hk,hK.2])
  have h4 : K' t/K t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith only [hK.1]) hn.le
  have ha : -1 < K' t/K t/Chart.m := (lt_div_iff₀ Chart.m_pos).mpr (by linarith only [h3,Chart.m_bounds.1])
  have hb := div_nonpos_of_nonpos_of_nonneg h4 Chart.m_pos.le
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv]
  constructor <;> linarith only [h1,h2,ha,hb]

theorem order {x y : ℤ} (hl : val x ∈ Locate.left) (hr : val y ∈ Locate.left) (ho : x < y) :
    Contact.height (val x) < Contact.height (val y) := by
  have hm : StrictMonoOn Contact.height Locate.left :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ hs => (rate hs).1.continuousAt.continuousWithinAt)
      (fun _ hs => (rate (interior_subset hs)).2.1)
  exact hm hl hr (div_lt_div_of_pos_right (by exact_mod_cast ho) S_pos)

theorem narrow {x y : ℤ} (hl : val x ∈ Locate.left) (hr : val y ∈ Locate.left)
    (ho : x ≤ y) (hw : 25*(y-x)*10^38 ≤ Dyadic.S) :
    Contact.height (val y)-Contact.height (val x) ≤ 1/10^38 := by
  have hu : val x ≤ val y := div_le_div_of_nonneg_right (by exact_mod_cast ho) S_pos.le
  have he := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (rate ht).1)
    (show ∀ t ∈ Locate.left, ‖deriv Contact.height t‖ ≤ 25 from fun t ht =>
      by rw [Real.norm_eq_abs,abs_of_pos (rate ht).2.1]; exact (rate ht).2.2)
    (convex_Icc _ _) hl hr
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)] at he
  refine ((le_abs_self _).trans he).trans ?_
  change 25*((y:ℝ)/Dyadic.S-(x:ℝ)/Dyadic.S) ≤ _
  rw [← sub_div,← mul_div_assoc,div_le_div_iff₀ S_pos (by positivity),_root_.one_mul]
  exact_mod_cast hw

end
end PeakEarly.Cert

