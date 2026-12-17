import Quartic77.Upper.Full.PairedVelocity
import Quartic77.Upper.Full.Balance
import Quartic77.Upper.Full.Drift
import Quartic77.Upper.Full.ShortPhysical
import Quartic77.Upper.Full.Long
import Quartic77.Upper.Height

/-! Separation by the energy at a single arbitrary point of the orbit. -/
namespace Whole77
open Quartic77.Fixed Set Quartic75.Dynamics
open Quartic77.Upper (ChartLoop)
open Quartic77.Upper.Clear (dec dec_pos dec_le)
open Full77.Upper (height found near)
noncomputable section
set_option autoImplicit false
variable {Γ : Set Plane} {l : ChartLoop Γ} {j : ℝ}

theorem dec_inv (n : ℕ) : dec n = 1/10^n := by rw [dec,one_div_pow]

theorem energy_eq (x y : ℝ) :
    Quartic77.Upper.Clear.energy x y = Full77.Upper.logHeight x y := by
  rw [Full77.Upper.logHeight,Chart.m_eq]
  rfl

structure High (l : ChartLoop Γ) (j : ℝ) : Prop where
  orbit : PeriodicOrbit Quartic77.Concrete.system Γ
  ellipse : ∀ t, 0 < Chart.K (l.z t).1 (l.z t).2
  high : dec 4000 ≤ level l j

theorem high_of_point (hp : PeriodicOrbit Quartic77.Concrete.system Γ)
    (hK : 0 < Chart.K (l.x j) (l.y j)) (hh : dec 4000 ≤ level l j) : High l j := by
  refine ⟨hp,?_,hh⟩
  rcases l.regions hp with h|h
  · exact h
  · exact (hK.not_gt (h j)).elim

theorem high_of_energy (hp : PeriodicOrbit Quartic77.Concrete.system Γ)
    (hK : 0 < Chart.K (l.x j) (l.y j))
    (hh : Chart.T+2*dec 4000 ≤ Quartic77.Upper.Clear.energy (l.x j) (l.y j)) : High l j := by
  apply high_of_point hp hK
  rw [energy_eq] at hh
  have he : Full77.Upper.logHeight (l.x j) (l.y j) =
      Chart.T+level l j+eps*Real.log (Aux.L (l.y j)) := by
    change Full77.Upper.logHeight (l.z j).1 (l.z j).2 =
      Chart.T+level l j+eps*Real.log (Aux.L (l.z j).2)
    unfold Full77.Upper.logHeight level height;ring
  rw [he] at hh
  have ht : Real.log (Aux.L (l.y j)) ≤ 1 := Full77.Upper.log_wall_hi (l.safe hp j).posQ (l.off j)
  have hs : eps ≤ dec 4000 := (le_mul_of_one_le_left eps_pos.le G_one).trans
    (Quartic77.Upper.Clear.esmall _ _ (by decide))
  linarith only [hh,hs,mul_le_mul_of_nonneg_left ht eps_pos.le]

theorem radius_le {x y : ℝ} (hu : 0 < Chart.Q x y) (hv : 0 < Chart.K x y) :
    x^2+y^2 ≤ -Chart.T-height x y := by
  have hh := Real.log_le_sub_one_of_pos hu
  have hk : Chart.K x y ≤ 1 := by
    change 1-p*(Aux.U x y)^2-q*(Aux.W x y)^2 ≤ 1
    have h₁ : 0 ≤ p := by linarith only [p_bounds.1]
    have h₂ : 0 ≤ q := by linarith only [q_bounds.1]
    linarith only [mul_nonneg h₁ (sq_nonneg (Aux.U x y)),mul_nonneg h₂ (sq_nonneg (Aux.W x y))]
  have hj := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hv.le hk) Chart.m_pos.le
  unfold height
  linarith only [hh,hj,Chart.Q_formula x y]

def core := scale 690
theorem core_pos : 0 < core := scale_pos _

namespace High
variable (H : High l j)
include H
theorem circle (t : ℝ) : 0 < Chart.Q (l.z t).1 (l.z t).2 := (l.safe H.orbit t).posQ
theorem drift (t : ℝ) : dec 4001 ≤ level l t ∧ |level l t-level l j| ≤ G^2*eps := by
  have he := l.energy_osc H.orbit j t
  rw [energy_eq,energy_eq] at he
  exact Full77.Upper.height_from_global (H.circle j) (H.ellipse j) (H.circle t) (H.ellipse t)
    (l.off t) H.high he

theorem short (hk : level l j∈near) : Γ∈found := by
  apply Full77.Upper.short_orbit H.orbit (l.back j)
  · rw [Aux.to_from _ (l.off j)];exact H.circle j
  · rw [Aux.to_from _ (l.off j)];exact H.ellipse j
  · rw [Aux.to_from _ (l.off j)];exact hk

theorem central (hd : -Chart.T-level l j ≤ scale 1400) (t : ℝ) :
    |l.x t| < core ∧ |l.y t| < core := by
  have hs := (H.drift t).2.trans (shrink_eps (n:=1400) (by decide))
  have he : (l.x t)^2+(l.y t)^2 ≤ -Chart.T-level l t := radius_le (H.circle t) (H.ellipse t)
  have hf : 100*scale 1400 ≤ core^2 := by
    rw [core,pow_two,scale_prod]
    exact (separated_scale 1399).trans (scale_anti (by decide))
  rw [abs_le] at hs
  rw [abs_lt,abs_lt]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    nlinarith only [he,hs.1,hd,hf,core_pos,scale_pos 1400,sq_nonneg (l.x t),sq_nonneg (l.y t)]

theorem safe (hd : scale 1400 ≤ -Chart.T-level l j) (t : ℝ) : Safe (level l t) := by
  obtain ⟨hu,hv⟩ := H.drift t
  have hs : 1/G ≤ dec 4001 := (dec_inv 50000).ge.trans (dec_le (by decide))
  refine ⟨hs.trans hu,?_⟩
  have ha := (abs_le.mp (hv.trans (shrink_eps (n:=1401) (by decide)))).2
  have hb : 100*scale 1401 ≤ scale 1400 := separated_scale 1400
  linarith only [ha,hb,hd,scale_anti (by decide : 1401 ≤ 1402),scale_pos 1401]

theorem bounded (hd : scale 1400 ≤ -Chart.T-level l j) :
    |Full77.Scalar.nominal F (level l j)| ≤ scale 1419 := by
  have ha (t : ℝ) : Adjacent (level l t) (level l j) :=
    ⟨H.safe hd t,H.safe hd j,(H.drift t).2⟩
  have hg : Free l := ⟨H.circle,H.ellipse,fun t => (H.safe hd t).mem⟩
  have hG : 0 < 1/G := one_div_pos.mpr G_pos
  obtain ⟨t,s,he⟩ := hg.balance (H.safe hd j).mem (fun t s =>
    ⟨(hG.trans_le ((ha t).factor_lo s)).ne',(hG.trans_le ((ha t).denom_lo s)).ne'⟩)
  have hh := (ha t).stable s
  have hr : F true s (level l t)-F false s (level l j) = -mean (level l j) := by linarith only [he]
  rw [hr,abs_neg,mean,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),div_le_iff₀ (by positivity : 0<2*Real.pi)] at hh
  have hm := mul_le_mul_of_nonneg_left (show 2*Real.pi ≤ 100 by linarith only [Real.pi_lt_four]) (scale_pos 1420).le
  exact hh.trans (hm.trans (by rw [mul_comm];exact separated_scale 1419))

theorem contact (hu : level l j ≤ 1/10^22) : Γ∈found := by
  by_cases h : level l j∈near
  · exact H.short h
  have hh : 0 < level l j := (dec_pos _).trans_le H.high
  have hd : scale 1400 ≤ -Chart.T-level l j := by
    linarith only [T_bounds.2,hu,scale_tiny (by decide : 1 ≤ 1400)]
  have hs := (le_abs_self _).trans (H.bounded hd)
  have hB : level l j∈Full77.band := ⟨by linarith only [hh],by linarith only [hu]⟩
  rw [Short.nominal hB] at hs
  have hi : scale 1419 ≤ 1/10^330 := (scale_anti (by decide : 1 ≤ 1419)).trans
    (by rw [scale,pow_one];exact ((dec_inv 50000).ge.trans (dec_le (by decide : 330 ≤ 50000))).trans_eq (dec_inv 330))
  by_cases he : level l j ≤ 1/10^39
  · have hl := Full77.Upper.nominal_at ((dec_inv 5000).ge.trans ((dec_le (by decide : 4000 ≤ 5000)).trans H.high)) he
    exact (hl.not_ge (hs.trans hi)).elim
  · have hb : 1/10^32 ≤ level l j := by
      by_contra! hc
      apply h
      constructor <;> linarith only [not_le.mp he,hc]
    exact ((Full77.Upper.nominal_bridge hb hu).not_ge (hs.trans hi)).elim

end High
end
end Whole77
