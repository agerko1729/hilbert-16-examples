import Quartic77.Upper.Detect.Critical
import Quartic77.Upper.Low.Contacts

/-! # Overlap of the active-cut interval with the interval above the saddle -/
namespace Quartic77.Upper.Detect
open Quartic75.Dynamics Fixed
open Low77.Turn (LogOK)
noncomputable section
set_option autoImplicit false
variable {F x y : ℝ}

private def mark (j : Bool) := if j then (93295:ℝ)/100000 else -93295/100000

private theorem mark_bound (j : Bool) :
    49/1000 ≤ Late77.Q (mark j) ∧ 1/100000 ≤ -Late77.K (mark j) := by
  let n : ℤ := if j then 93295 else -93295
  have he : Low77.Fine.Fit (Low77.Fine.intI n n 100000) (mark j) :=
    Low77.Fine.intF n n 100000 (by norm_num) (by cases j <;>norm_num [n,mark])
  have hq := ((Low77.Fine.QF he).range 49 1000 1000 (by cases j <;>decide +kernel)).1
  have hk := ((Low77.Fine.KF he).neg.range 1 500000 100000 (by cases j <;>decide +kernel)).1
  push_cast at hq hk
  exact ⟨hq,hk⟩

theorem low_active (h : Real.exp F ≤ 4818/100000) (j : Bool) : active F j := by
  obtain ⟨ha,hb⟩ := mark_bound j
  have hw := loss (x:=mark j) (j:=j) ⟨by linarith only [ha],by linarith only [hb]⟩
    (by cases j <;> norm_num [sign,mark])
  change Real.log (Late77.Q (mark j))+Real.log (Late77.K (mark j))/Chart.m+(mark j-top j)^2 ≤ _ at hw
  rw [Chart.m_eq] at hw
  have hf := (LogOK.bounds (l:=4818) (r:=4818) (n:=100000) (u:= -304) (v:= -303) (m:=100)
    (by decide +kernel) (x:=4818/100000) (by norm_num)).2
  have hq := (LogOK.bounds (l:=49) (r:=49) (n:=1000) (u:= -302) (v:= -3) (m:=100)
    (by decide +kernel) (x:=49/1000) (by norm_num)).1
  have hk := (LogOK.bounds (l:=1) (r:=1) (n:=100000) (u:= -12) (v:=0) (m:=1)
    (by decide +kernel) (x:=1/100000) (by norm_num)).1
  push_cast at hf hq hk
  have hv := Real.log_le_log (by norm_num : (0:ℝ)<1/100000) hb
  rw [Real.log_neg_eq_log] at hv
  have he : Clear.dec 2000000 ≤ 1/1000 :=
    (Clear.dec_le (by decide : 3 ≤ 2000000)).trans (by norm_num [Clear.dec])
  unfold active
  linarith only [he,hw,hf,hq,hk,hv,sq_nonneg (mark j-top j),
    Real.log_le_log (by norm_num : (0:ℝ)<49/1000) ha,
    (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<4818/100000)).mpr h]

theorem saddle_bound : M false ≤ -43431/10000 := by
  have hp := Low77.Fine.pF.range 10132168 10132169 10000000 (by decide +kernel)
  push_cast at hp
  change 10132168/10000000 ≤ (par false:ℝ) ∧ (par false:ℝ) ≤ 10132169/10000000 at hp
  have hz : Z false ≤ 1305/100000 := by
    have hv := mul_le_mul_of_nonneg_right hp.1 (zp false).le
    linarith only [hv,hp.2,zeq false]
  have hk : kZ false ≤ 5/10^6 := by unfold kZ; linarith only [hp.2]
  have hq := (LogOK.bounds (l:=1305) (r:=1305) (n:=100000) (u:= -50000) (v:= -43389) (m:=10000)
    (by decide +kernel) (x:=1305/100000) (by norm_num)).2
  have hb := (LogOK.bounds (l:=5) (r:=5) (n:=1000000) (u:= -13) (v:= -12) (m:=1)
    (by decide +kernel) (x:=5/10^6) (by norm_num)).2
  push_cast at hq hb
  rw [M,Chart.m_eq]
  linarith only [Real.log_le_log (zp false) hz,Real.log_le_log (kzp false) hk,hq,hb]

theorem Spot.above_saddle (h : Spot F x y) (hf : 130/10000 < Real.exp F) :
    1/10^30 ≤ |W x y| := by
  have hp := (LogOK.bounds (l:=130) (r:=130) (n:=10000) (u:= -43429) (v:= -43000) (m:=10000)
    (by decide +kernel) (x:=130/10000) (by norm_num)).1
  push_cast at hp
  have hh : 1/10000 ≤ f x y - M false := by
    linarith only [hp,(Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<130/10000)).mpr hf.le,
      h.raw,db',saddle_bound]
  have hv : 1/2000000 ≤ Z false*(f x y-M false)+(Q x y-Z false)^2/4 := by
    linarith only [mul_le_mul (zb false).1 hh (by norm_num) (zp _).le,sq_nonneg (Q x y-Z false)]
  have he := mul_le_mul (par_b false).1.le hv (by norm_num) (by linarith only [(par_b false).1])
  have hg : -11 ≤ gap false := by
    change -11 ≤ (Data.p:ℝ)-(Data.q:ℝ)
    linarith only [Chart.p_bounds.1,Chart.q_bounds.2]
  have hd := parabola false h.posQ h.negative
  change _ + gap false*(W x y)^2 ≤ 0 at hd
  have hw : 1/10^8 ≤ (W x y)^2 := by
    linarith only [hd,he,mul_le_mul_of_nonneg_right hg (sq_nonneg (W x y))]
  nlinarith only [hw,sq_abs (W x y),abs_nonneg (W x y)]

theorem Track.above_saddle {Γ : Set Plane} {l : ChartLoop Γ} (h : Track l F)
    (hf : 130/10000 < Real.exp F) (t : ℝ) : 1/10^30 ≤ |𝒲 l t| :=
  (h.point t).above_saddle hf

end
end Quartic77.Upper.Detect
