import Quartic77.Upper.Detect.Areas

/-! Identification of the two rational one-forms and their restrictions to the cut. -/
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

open Tau (P nx ny den)
open Cap77.Geom (plus prod)
open Quartic77.Fixed.Dyadic.ChordForm (psi df)
abbrev Ψ (x y a b : ℝ) := psi x (U x y) (W x y) (U a b) (W a b)
abbrev df₀ (x y a b : ℝ) := df (U x y) (W x y) (U a b) (W a b)
theorem nu : (Data.nu:ℝ)=1/m := by simp only [Data.nu,Rat.cast_div,Rat.cast_one,Chart.m]
variable {F x y x' y' : ℝ}
namespace Area
variable (h : Area x y)
include h
theorem pristine (a b : ℝ) : Tau.Ry false x y a b = Q x y*K x y*df₀ x y a b := by
  simp only [Tau.Ry,Tau.step,Bool.false_eq_true,if_false,zero_mul,add_zero,nu]
  change K x y*Clear.dq x y a b + 1/m*Q x y*Clear.dk x y a b =
    Q x y*K x y*(Clear.dq x y a b/Q x y+Clear.dk x y a b/K x y/m)
  field_simp [h.qp.ne',h.kn.ne,Chart.m_pos.ne']

theorem first : Tau.first.val false x y = Q x y*K x y*df₀ x y 1 0 := by
  simp only [Tau.first,Tau.Term.val,Tau.pristine_eq,Tau.num,Tau.sig,Bool.false_eq_true,if_false,
    Int.cast_one,Int.cast_zero,zero_mul,sub_zero,h.pristine]

theorem value (a b : Tau.Term) :
    P (Tau.nume a b) false x y = Ψ x y (a.val false x y) (b.val false x y) := by
  rw [P,Tau.nume_eq,h.pristine,den0]
  simp only [Tau.prod,Tau.perturbation,Tau.step,Bool.false_eq_true,if_false,zero_mul,add_zero]
  generalize a.val false x y = u,b.val false x y = v
  change (Q x y*K x y*Fixed.Aux.omega (U x y) (W x y) (U u v) (W u v)-
    Fixed.Aux.T x*(Q x y*K x y*df₀ x y u v))/(Q x y*K x y)^2=
    (Fixed.Aux.omega (U x y) (W x y) (U u v) (W u v)-Fixed.Aux.T x*df₀ x y u v)/(Q x y*K x y)
  field_simp [h.qp.ne',h.kn.ne]

theorem xval : P nx false x y = Ψ x y 1 0 := by
  simp only [nx,h.value,Tau.Term.val,Int.cast_one,Int.cast_zero]
theorem yval : P ny false x y = Ψ x y 0 1 := by
  simp only [ny,h.value,Tau.Term.val,Int.cast_one,Int.cast_zero]
theorem pull (a b : ℝ) : P nx false x y*a+P ny false x y*b=Ψ x y a b := by
  rw [h.xval,h.yval]
  unfold Ψ psi df
  simp only [Fixed.Aux.omega,Fixed.Aux.dK,Fixed.Aux.dQ,U,W,Fixed.Aux.U,Fixed.Aux.W]
  ring
end Area
theorem Spot.matching {n : ℕ} (h : Spot F x y) (h' : Area x' y') (ha : Pair (dec (160000+n)) x y x' y')
    (a b : ℝ) : |Fixed.Aux.theta x y a b - Ψ x' y' a b| ≤ dec n*(|a|+|b|) := by
  have hc := ha.comp h.area h' Pair.keys.2.2.2.2.1 true false
  have hd := ha.comp h.area h' Pair.keys.2.2.2.2.2 true false
  have he : 10^160000*dec (160000+n) ≤ dec n := small (by omega)
  rw [←Tau.actual h.toSafe,←h'.pull,
    show ∀ A B C D : ℝ, A*a+B*b-(C*a+D*b)=(A-C)*a+(B-D)*b by intros;ring,mul_add]
  exact plus (prod (hc.sub.trans he) le_rfl) (prod (hd.sub.trans he) le_rfl)

theorem Spot.actual (h : Spot F x y) (a b : ℝ) :
    |Fixed.Aux.theta x y a b| ≤ 10^160000*(|a|+|b|) := by
  have hc := h.area.self.comp h.area h.area Pair.keys.2.2.2.2.1 true false
  have hd := h.area.self.comp h.area h.area Pair.keys.2.2.2.2.2 true false
  rw [←Tau.actual h.toSafe,mul_add]
  exact plus (prod hc.fst le_rfl) (prod hd.fst le_rfl)

theorem log_close {a b : ℝ} {n k : ℕ} (ha : dec k ≤ a) (hb : dec k ≤ b)
    (ht : |a-b| ≤ dec (k+n)) : |Real.log a-Real.log b| ≤ dec n := by
  rw [dec_add] at ht
  exact le_of_mul_le_mul_left ((Clear.log_change (dec_pos _) ha hb).trans ht) (dec_pos _)

theorem close_f {n k : ℕ} (hk : 40000+n ≤ k) (h : Area x y) (h' : Area x' y')
    (g : Pair (dec k) x y x' y') : |f x y-f x' y'| ≤ dec n := by
  have ha : |Q x y-Q x' y'| ≤ dec (20+(n+1)) := g.qk.1.sub.trans (small (by omega))
  have hb : |-K x y- -K x' y'| ≤ dec (37000+(n+1)) := by
    rw [neg_sub_neg,abs_sub_comm]
    exact g.qk.2.sub.trans (small (by omega))
  have hu := log_close h.lowerQ h'.lowerQ ha
  have hv := log_close h.lowerK h'.lowerK hb
  simp only [Real.log_neg_eq_log] at hv
  rw [f,f,Chart.m_eq,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2,
    two_dec (le_refl (n+1)),dec_pos (n+1)]
end Detect

end
end Quartic77.Upper
