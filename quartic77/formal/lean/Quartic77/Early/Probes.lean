import Quartic77.Early.Coordinates
import Quartic77.Exterior.PKProbeHeight

/- Adapted from Quartic75.Exterior.PEProbe. -/

/-! # The earlier peaks parametrized by the abscissa of their left contact -/
namespace Early77.Cert
open Quartic77.Fixed Set Quartic77.Fixed.Dyadic
open MidChord.Poly.Model (val)
open Fine77
open _root_.Dyadic (S_pos)
open PK77.Cert (lit litF ki kiF logF logOK fi slot)
set_option autoImplicit false
set_option maxRecDepth 8192

structure Probe (l0 a0 u v : ℤ) : Prop where
  left : slot (lit l0) (-94) (-35) 100
  turn : slot (lit a0) 1 25 25
  gap : slot (subI (QI (lit l0)) (lit a0)) 0 1 1
  hz : logOK (QI (lit l0)) u
  hk : logOK (ki (lit l0)).neg v
  scale : slot (fi u v) (-30155) (-2370) 10000

noncomputable section
variable {l0 a0 u v : ℤ}

theorem interval_window {F : ℝ} (hF : -30155/10000 < F ∧ F < -2370/10000) : Window F := by
  have hl := (show Low77.LogOK 49 49 1000 (-30161) (-30156) 10000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  have hr := (show Low77.LogOK 79 79 100 (-2358) (-2356) 10000 by decide +kernel).bounds ⟨le_rfl,le_rfl⟩
  push_cast at hl hr
  exact ⟨(Real.log_le_iff_le_exp (by positivity)).mp (by linarith only [hl.2,hF.1]),
    (Real.le_log_iff_exp_le (by positivity)).mp (by linarith only [hr.1,hF.2])⟩

theorem launch {F : ℝ} (hf : -30155/10000 < F ∧ F < -2370/10000) :
    h F ∈ Peak77.Scalar.launch false ∧ 10/100 < h F := by
  change (5/10^6 < Peak77.F0-F ∧ Peak77.F0-F < 293/100-1/10^6) ∧ 10/100 < Peak77.F0-F
  have he := PK77.Cert.F0fit.range (-11) (-10) 100 (by decide +kernel)
  push_cast at he
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [he.1,he.2,hf.1,hf.2]

namespace Probe
variable (P : Probe l0 a0 u v)
include P

theorem range : -30155/10000 < Contact.height (val l0) ∧ Contact.height (val l0) < -2370/10000 := by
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
    linarith only [hh.right.1,Low77.ep_left.1,P.point.2]
  exact ((hh.contacts.root (by linarith only [P.point.2])
    ⟨by linarith only [hq.1],by linarith only [hk.1]⟩ rfl).resolve_right hr.ne).symm

theorem turn_le : 1/25 ≤ val a0 ∧ val a0 ≤ Z (Contact.height (val l0)) := by
  rw [Z,P.left_eq]
  have ht := (P.turn.bounds (litF a0)).1
  have ha := (P.gap.bounds ((QF (litF l0)).sub (litF a0))).1
  push_cast at ht ha
  exact ⟨ht.le,by linarith only [ha]⟩

end Probe

private theorem rate {t : ℝ} (ht : t ∈ Locate.left) :
    DifferentiableAt ℝ Contact.height t ∧ 0 < deriv Contact.height t ∧ deriv Contact.height t ≤ 65 := by
  obtain ⟨hl,hr⟩ := Locate.ql ht
  have hp : 0 < Q t := lt_trans (by norm_num) hl
  have hk := (Locate.kl ht).1
  have hn : K t < 0 := by linarith only [hk]
  have hK := Locate.kp_size (u:=t) (by linarith only [ht.1]) (by linarith only [ht.2])
  have hd : HasDerivAt Contact.height (Q' t/Q t + K' t/K t/Chart.m) t :=
    ((Late77.Wall.qd t).log hp.ne').add (((Late77.Wall.kd t).log hn.ne).div_const Chart.m)
  have h1 : 1/2 ≤ Q' t/Q t := by rw [le_div_iff₀ hp,Q']; linarith only [ht.2,hr]
  have h2 : Q' t/Q t ≤ 64 := by rw [div_le_iff₀ hp,Q']; linarith only [ht.1,hl]
  have h3 : -18 ≤ K' t/K t := (le_div_iff_of_neg hn).mpr (by linarith only [hk,hK.2])
  have h4 : K' t/K t ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith only [hK.1]) hn.le
  have ha : -1/2 < K' t/K t/Chart.m := (lt_div_iff₀ Chart.m_pos).mpr (by linarith only [h3,Chart.m_bounds.1])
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

private theorem height_sub {x y : ℝ} (hl : x ∈ Locate.left) (hr : y ∈ Locate.left)
    (ho : x ≤ y) : Contact.height y-Contact.height x ≤ (19/10)*(y-x)/Q x := by
  have hq : 0 < Q x := lt_trans (by norm_num) (Locate.ql hl).1
  have hq' : 0 < Q y := lt_trans (by norm_num) (Locate.ql hr).1
  have hk : 0 < -K y := lt_trans (by norm_num) (Locate.kl hr).1
  have hv : -K y ≤ -K x := by
    rw [Locate.Kfact,Locate.Kfact]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left ho _) Contact.a_pos.le)
      (sub_le_sub_left ho _) (by linarith only [hr.2,Low77.ep_right.1])
      (mul_nonneg Contact.a_pos.le (by linarith only [hl.2,Low77.ep_left.1]))
  have hs := div_le_div_of_nonneg_right (Real.log_le_log hk hv) Chart.m_pos.le
  rw [Real.log_neg_eq_log,Real.log_neg_eq_log] at hs
  have ht := Real.log_le_sub_one_of_pos (div_pos hq' hq)
  rw [Real.log_div hq'.ne' hq.ne',div_sub_one hq.ne'] at ht
  have hh : Q y-Q x ≤ (19/10)*(y-x) := by
    rw [Low77.Q_eq,Low77.Q_eq]
    linarith only [mul_le_mul_of_nonneg_right (show -(x+y) ≤ 19/10 by
      linarith only [hl.1,hr.1]) (sub_nonneg.mpr ho)]
  change (Real.log (Q y)+Real.log (K y)/Chart.m) - (Real.log (Q x)+Real.log (K x)/Chart.m) ≤ _
  linarith only [hs,ht,div_le_div_of_nonneg_right hh hq.le]

theorem narrow {x y : ℤ} (hl : val x ∈ Locate.left) (hr : val y ∈ Locate.left)
    (ho : x ≤ y) (hw : 19*(y-x)*10^38 ≤ 10*(QI (lit x)).lo) :
    Contact.height (val y)-Contact.height (val x) ≤ 1/10^38 := by
  have hu : val x ≤ val y := div_le_div_of_nonneg_right (by exact_mod_cast ho) S_pos.le
  refine (height_sub hl hr hu).trans ?_
  have hq := (QF (litF x)).1
  have hp : 0 < Q (val x) := lt_trans (by norm_num) (Locate.ql hl).1
  have h1 : 19*((y:ℝ)-x)*10^38 ≤ 10*((QI (lit x)).lo:ℝ) := by exact_mod_cast hw
  rw [div_le_iff₀ hp]
  change 19/10*((y:ℝ)/_root_.Dyadic.S-(x:ℝ)/_root_.Dyadic.S) ≤ _
  rw [← sub_div,← mul_div_assoc,div_le_iff₀ S_pos]
  linarith only [hq,h1]

end

noncomputable section
namespace P00
theorem probe : Probe l0 a0 (-3015659111) (1192999316) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P00

namespace P01
theorem probe : Probe l0 a0 (-3015659111) (1192999316) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P01

theorem Pair0.order : P00.F0 < P01.F0 :=
  Cert.order P00.probe.point P01.probe.point (by decide +kernel)

theorem Pair0.width : P01.F0 - P00.F0 ≤ 1/10^38 :=
  narrow P00.probe.point P01.probe.point (by decide +kernel) (by decide +kernel)

namespace P10
theorem probe : Probe l0 a0 (-753899833) (648549475) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P10

namespace P11
theorem probe : Probe l0 a0 (-753899833) (648549475) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P11

theorem Pair1.order : P10.F0 < P11.F0 :=
  Cert.order P10.probe.point P11.probe.point (by decide +kernel)

theorem Pair1.width : P11.F0 - P10.F0 ≤ 1/10^38 :=
  narrow P10.probe.point P11.probe.point (by decide +kernel) (by decide +kernel)

namespace P20
theorem probe : Probe l0 a0 (-238479383) (-388655273) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P20

namespace P21
theorem probe : Probe l0 a0 (-238479383) (-388655273) := by constructor <;> decide +kernel
theorem win : Window F0 := probe.win
theorem good : Good F0 := win.good
theorem left : l F0 = val l0 := probe.left_eq
theorem turn : 1/25 ≤ val a0 ∧ val a0 ≤ Z F0 := probe.turn_le
theorem mem : h F0 ∈ Peak77.Scalar.launch false ∧ 10/100 < h F0 := launch probe.range
end P21

theorem Pair2.order : P20.F0 < P21.F0 :=
  Cert.order P20.probe.point P21.probe.point (by decide +kernel)

theorem Pair2.width : P21.F0 - P20.F0 ≤ 1/10^38 :=
  narrow P20.probe.point P21.probe.point (by decide +kernel) (by decide +kernel)

theorem separated01 : P01.F0 < P10.F0 := Cert.order P01.probe.point P10.probe.point (by decide +kernel)
theorem separated12 : P11.F0 < P20.F0 := Cert.order P11.probe.point P20.probe.point (by decide +kernel)

end
end Early77.Cert
