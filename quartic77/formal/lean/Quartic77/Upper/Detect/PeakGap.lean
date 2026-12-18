import Quartic77.Upper.Detect.Axis
import Quartic77.Upper.Exterior.Vertices
import Quartic77.Upper.Exterior.WholeMargin

/-! Uniform separation of the height of an arbitrary orbit from the peak. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open Peak77.Whole (height)
variable {x y F : ℝ} {Γ : Set Plane} {l : ChartLoop Γ}

theorem db' : 2*drift ≤ 1/10^150 := by
  rw [←one_div_pow];exact two_dec (by decide : 150+1 ≤ 50000000)
theorem gp : 1 ≤ gap true ∧ gap true ≤ 11 := by
  change 1 ≤ q-p ∧ q-p ≤ 11
  constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2,Chart.q_bounds.1,Chart.q_bounds.2]

theorem Spot.narrow (h : Spot F x y) (j : Bool) (hf : M j-1/10^80 ≤ F)
    (ht : -(1/10^76) ≤ gap j*(transverse j x y)^2) :
    |Q x y-Z j| ≤ 1/10^35 ∧ gap j*(transverse j x y)^2 ≤ 1/10^76 := by
  have hl : 1 ≤ (par j:ℝ) := by linarith only [(par_b j).1]
  have hd : -(1/10^79) ≤ f x y-M j := by linarith only [hf,h.raw,db']
  have hi := mul_le_mul_of_nonneg_left hd (zp j).le
  have hj : -(1/10^79) ≤ Z j*(f x y-M j) := by linarith only [hi,(zb j).2]
  have hz := mul_le_mul_of_nonneg_left hj (le_trans (by norm_num) hl)
  have hu := mul_le_mul_of_nonneg_right hl (sq_nonneg (Q x y-Z j))
  have hh := parabola j h.posQ h.negative
  have hp : (Q x y-Z j)^2/4+gap j*(transverse j x y)^2 ≤ 1/10^76 := by
    linarith only [hh,hz,(par_b j).2,hu]
  exact ⟨by nlinarith only [hp,ht,sq_abs (Q x y-Z j)],
    by linarith only [hp,sq_nonneg (Q x y-Z j)]⟩

theorem Track.peak (h : Track l F) : F < M true-1/10^80 := by
  by_contra! hf
  have ht (t : ℝ) : (transverse true (l.x t) (l.y t))^2 ≤ gap true*(transverse true (l.x t) (l.y t))^2 :=
    le_mul_of_one_le_left (sq_nonneg _) gp.1
  have ha (t : ℝ) := (h.point t).narrow true hf (by linarith only [ht t,sq_nonneg (transverse true (l.x t) (l.y t))])
  refine h.no_axis true ?_ (fun t => (ha t).1)
  intro t
  nlinarith only [ht t,(ha t).2,sq_abs (transverse true (l.x t) (l.y t))]

theorem Track.saddle (h : Track l F) (hf : M false-1/10^80 ≤ F)
    (ht : ∀ t, |W (l.x t) (l.y t)| ≤ 1/10^40) : False := by
  have hg : -11 ≤ gap false := by
    change -11 ≤ p-q
    linarith only [Chart.p_bounds.1,Chart.q_bounds.2]
  refine h.no_axis false (fun t => (ht t).trans (by norm_num)) ?_
  intro t
  refine ((h.point t).narrow false hf ?_).1
  change _ ≤ gap false*(W (l.x t) (l.y t))^2
  have ha := pow_le_pow_left₀ (abs_nonneg _) (ht t) 2
  rw [sq_abs] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right hg (sq_nonneg (W (l.x t) (l.y t)))]

theorem crest : height (M true)=Peak77.Whole.B Peak77.Whole.C := by
  have ha : Peak77.Nominal.kAt (M true) (Z true)=kZ true := by
    rw [Peak77.Nominal.kAt,M,add_sub_cancel_left,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_log (kzp _)]
  rw [←zpeak]
  exact ((Peak77.Whole.turn_iff (zp true)).mp ((kline true).trans ha.symm)).symm

theorem tall : dec 2793 ≤ height (M true) := by
  rw [crest,Peak77.Whole.B,show dec 2793=dec 2789*dec 4 from dec_add 2789 4]
  apply mul_le_mul _ _ (dec_pos _).le (pow_nonneg (zp true).le _)
  · exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10) (by rw [zpeak];linarith only [Peak77.Whole.bounds.1]) _
  · norm_num only [dec];linarith only [Peak77.Whole.bounds.2.1]

theorem Track.deficit (h : Track l F) :
    height F + Peak77.Whole.D^6 ≤ Peak77.Whole.B Peak77.Whole.C := by
  rw [←crest,show Peak77.Whole.D^6=dec 18000 from (dec_mul 3000 6).symm]
  by_contra! hn
  have ha : dec 3000 ≤ height F := by
    linarith only [hn,tall,dec_le (by decide : 3000 ≤ 18000),two_dec (by decide : 2793+1 ≤ 3000)]
  have hg (x : ℝ) : Real.log (height x)=m*x-Real.log q := by
    rw [height,Real.log_div (Real.exp_ne_zero _) Peak77.Coords.q_pos.ne',Real.log_exp];rfl
  have hu := log_line (Peak77.Whole.height_pos (M true)) (Peak77.Whole.height_pos F)
  rw [hg,hg,Chart.m_eq] at hu
  have hb : dec 80 ≤ 2789*(M true-F) := by
    rw [dec,one_div_pow];linarith only [h.peak]
  have hv := mul_le_mul ha hb (dec_pos 80).le (Peak77.Whole.height_pos F).le
  rw [←dec_add] at hv
  linarith only [hv,hu,hn,dec_le (by decide : 3000+80 ≤ 18000)]

theorem Track.turns (h : Track l F) : ∃ a b, Peak77.Nominal.Turns F a b :=
  Peak77.Nominal.exists_turns ((lt_add_of_pos_right _ (pow_pos (dec_pos 3000) _)).trans_le h.deficit)
end Detect

end
end Quartic77.Upper
