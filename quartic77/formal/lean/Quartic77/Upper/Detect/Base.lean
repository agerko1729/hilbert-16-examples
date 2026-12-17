import Quartic77.Upper.Detect.Eval

/-! Two rational functions for integrating on each regular arc. -/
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

open Full77.Touch (Duo)
open Tau (Term)
open Tau.Term (int)
local infixl:65 " +ₜ " => Term.add
local infixl:65 " -ₜ " => Term.sub
local infixl:70 " *ₜ " => Term.mul
def T0 := (Tau.base .a0 +ₜ Tau.base .a1 *ₜ Tau.Q +ₜ Tau.square Tau.Q) *ₜ Tau.w -ₜ
  (Tau.base .a3 +ₜ Tau.base .a4 *ₜ Tau.Q +ₜ Tau.base .a5 *ₜ Tau.square Tau.Q) *ₜ Tau.u
def TB := T0 -ₜ Tau.base .g *ₜ int 2789 *ₜ Tau.K
def TC := int 2789 *ₜ (T0 -ₜ Tau.base .g *ₜ Tau.K) -ₜ Tau.T
def TK := Tau.Q *ₜ Tau.K
def primB (x y : ℝ) := Peak77.Nominal.base (U x y) (W x y)
def primC (x y : ℝ) := Quartic77.Fixed.Dyadic.ChordForm.F x (U x y) (W x y)
def raw (x y : ℝ) := (Quartic77.Fixed.Dyadic.ChordForm.H₁ (Q x y)*W x y-
    Quartic77.Fixed.Dyadic.ChordForm.H₂ (Q x y)*U x y)/((Q x y)^2*(-K x y))

theorem feasible : Pair.ok TB ∧ Pair.ok TC ∧ Pair.ok TK := by decide +kernel
variable {x y : ℝ}
local notation "v" => Term.val false x y
local notation "E₀" => Quartic77.Fixed.Dyadic.ChordForm.E (Q x y) (U x y) (W x y)

theorem t0_eq : v T0=E₀ := by
  simp only [T0,Tau.square,Term.val,Tau.u_eq,Tau.w_eq,Tau.Q_eq,Tau.base,Tau.num,Chord.center,
    Quartic77.Fixed.Dyadic.ChordForm.E,Fixed.Aux.A1,Fixed.Aux.A2,Tau.one,one_mul,pow_two];rfl
theorem tk_eq : v TK=Q x y*K x y := by rw [TK,Term.val,Tau.Q_eq,Tau.K_eq];rfl
theorem tc_eq : v TC / v TK=primC x y := by
  simp only [TC,Term.val,Int.cast_ofNat,←Chart.m_eq,Tau.K_eq,t0_eq,Tau.T_eq,tk_eq];rfl
theorem tb_eq (h : Area x y) : v TB / v TK=primB x y := by
  simp only [TB,Term.val,Int.cast_ofNat,←Chart.m_eq,Tau.K_eq,t0_eq,tk_eq]
  change (E₀-(Data.g:ℝ)*m*K x y)/(Q x y*K x y)=E₀/(Q x y*K x y)-(Data.g:ℝ)*m/Q x y
  field_simp [h.qp.ne',h.kn.ne]
theorem Pair.base {δ a b : ℝ} (h : Pair δ x y a b) (ha : Area x y) (hb : Area a b) :
    Duo δ 80000 (primB x y) (primB a b) ∧ Duo δ 80000 (primC x y) (primC a b) := by
  have hd := (h.bound TK feasible.2.2 false false).flip.inv (i:=37020)
    (by rw [←dec_inv,tk_eq];exact le_neg.mp ha.base) (by rw [←dec_inv,tk_eq];exact le_neg.mp hb.base)
  have ht (T : Term) (hg : ok T) : Duo δ 80000
      (v T/v TK) (T.val false a b/TK.val false a b) := by
    have hh := ((h.bound T hg false false).flip.prod hd).grow (i:=80000) (by decide)
    simpa only [div_eq_mul_inv,inv_neg,neg_mul_neg] using hh
  exact ⟨by rw [←tb_eq ha,←tb_eq hb];exact ht TB feasible.1,by rw [←tc_eq,←tc_eq];exact ht TC feasible.2.1⟩

theorem base_der {x y : ℝ → ℝ} {t a b : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
    (h : Area (x t) (y t)) :
    HasDerivAt (fun s => primB (x s) (y s))
      (Ψ (x t) (y t) a b-primC (x t) (y t)*df₀ (x t) (y t) a b-raw (x t) (y t)*Clear.dq (x t) (y t) a b) t := by
  have hu : HasDerivAt (fun s => U (x s) (y s)) (U a b) t := (hx.const_mul c).sub (hy.const_mul e)
  have hw : HasDerivAt (fun s => W (x s) (y s)) (W a b) t := (hx.const_mul e).add (hy.const_mul c)
  have hz : HasDerivAt (fun s => Q (x s) (y s)) (Clear.dq (x t) (y t) a b) t :=
    Quartic77.Fixed.Dyadic.ChordForm.Q_deriv hu hw
  have hp := Quartic77.Fixed.Dyadic.ChordForm.primitive_deriv (x t) hu hw h.qp.ne' h.kn.ne
  have hg := (hasDerivAt_const t ((Data.g:ℝ)*m)).div hz h.qp.ne'
  apply (hp.sub hg).congr_deriv
  change Ψ (x t) (y t) a b-(primC (x t) (y t)*df₀ (x t) (y t) a b+
    Quartic77.Fixed.Dyadic.ChordForm.dzCoeff (Q (x t) (y t)) (K (x t) (y t))
      (U (x t) (y t)) (W (x t) (y t))*Clear.dq (x t) (y t) a b)-_=_
  simp only [raw,Quartic77.Fixed.Dyadic.ChordForm.dzCoeff,mul_neg,div_neg]
  ring
end Detect

end
end Quartic77.Upper
