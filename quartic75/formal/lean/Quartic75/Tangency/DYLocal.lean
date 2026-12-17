import Quartic75.Tangency.DYFunctions
import Quartic75.Tangency.DYRealWall
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Taylor series of the rational functions in the chord integrand -/

namespace ChordFormula
noncomputable section
open Quartic75 Quartic75.RealJet
open PowerSeries (C coeff constantCoeff)
open Dyadic.ChordForm (wallU wallW)
local notation "PS" => PowerSeries ℝ
local notation "ξ" => Dyadic.Contact.xi
local notation "Z" => Dyadic.Contact.Q
local notation "k" => Dyadic.Contact.K
local notation "diff" => PowerSeries.derivative ℝ

private structure Local (f : ℝ → ℝ) (p : PS) : Prop where
  analytic : AnalyticAt ℝ (fun y => f (ξ+y)) 0
  eq : jet (fun y => f (ξ+y)) = p

private theorem local_const (a : ℝ) : Local (fun _ => a) (C a) :=
  ⟨analyticAt_const,jet_const a⟩

namespace Local
variable {f g : ℝ → ℝ} {s t : PS}

private theorem rename (hf : Local f s) (h : ∀ x, f x = g x) : Local g s :=
  funext h ▸ hf

private theorem plus (hf : Local f s) (hg : Local g t) :
    Local (fun x => f x+g x) (s+t) := by
  refine ⟨hf.analytic.fun_add hg.analytic, ?_⟩
  exact (jet_add hf.analytic hg.analytic).trans (congrArg₂ (·+·) hf.eq hg.eq)

private theorem minus (hf : Local f s) (hg : Local g t) :
    Local (fun x => f x-g x) (s-t) := by
  refine ⟨hf.analytic.fun_sub hg.analytic, ?_⟩
  exact (jet_sub hf.analytic hg.analytic).trans (congrArg₂ (·-·) hf.eq hg.eq)

private theorem prod (hf : Local f s) (hg : Local g t) :
    Local (fun x => f x*g x) (s*t) := by
  refine ⟨hf.analytic.fun_mul hg.analytic, ?_⟩
  exact (jet_mul hf.analytic hg.analytic).trans (congrArg₂ (·*·) hf.eq hg.eq)

private theorem divide (hf : Local f s) (hg : Local g t)
    (h : constantCoeff t ≠ 0) :
    Local (fun x => f x/g x) (s*t⁻¹) := by
  rw [← hg.eq,jet_zero] at h
  refine ⟨hf.analytic.fun_div hg.analytic h, ?_⟩
  exact (jet_div hf.analytic hg.analytic h).trans
    (congrArg₂ (fun a b : PS => a*b⁻¹) hf.eq hg.eq)

private theorem pow (hf : Local f s) (l : ℕ) :
    Local (fun x => f x^l) (s^l) := by
  refine ⟨hf.analytic.fun_pow l, ?_⟩
  exact (jet_pow hf.analytic l).trans (congrArg (·^l) hf.eq)

private theorem differentiated (hf : Local f s) :
    Local (_root_.deriv f) (diff s) := by
  have h := funext (deriv_comp_const_add f ξ)
  constructor
  · rw [← h]
    exact hf.analytic.deriv
  · rw [← h,jet_deriv,hf.eq]

private theorem quadratic (hf : Local f s) (a b c : ℝ) :
    Local (fun x => a+b*f x+c*(f x)^2) (ChordFormula.quadratic a b c s) := by
  apply ((local_const a).plus (hf.prod ((local_const b).plus ((local_const c).prod hf)))).rename
  intro x
  ring

end Local

private theorem lineJet (a b : Term) :
    jet (fun y => a.val + b.val*y) = toSeries [a,b] := by
  rw [jet_add (by fun_prop) (by fun_prop),jet_const_mul,jet_const,jet_id]
  ext n
  rw [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C,PowerSeries.coeff_X,
    toSeries,PowerSeries.coeff_mk]
  by_cases hn : n < 2
  · interval_cases n <;> simp [atD]
  · rw [atD_out (by simp; omega),Term.val_zero]
    simp [show n ≠ 0 by omega,show n ≠ 1 by omega]

private theorem hz : Local Z (toSeries Q) := ⟨RealWall.Q_analytic _,RealWall.Q_jet⟩
private theorem hk : Local k (toSeries K) := ⟨RealWall.K_analytic _,RealWall.K_jet⟩

private theorem hx : Local (fun x => x) (toSeries X) := by
  refine ⟨by fun_prop, ?_⟩
  simp only [X,← lineJet,x,Term.val_real,Term.val_one,one_mul]

private theorem hu : Local wallU (toSeries U) := by
  refine ⟨by unfold wallU Aux.U; fun_prop, ?_⟩
  rw [U,← lineJet]
  congr 1
  funext y
  simp only [Term.val_add,Term.val_mul,x,d,Term.val_real,val_datum,
    data_c,data_e,wallU,Aux.U]
  ring

private theorem hw : Local wallW (toSeries W) := by
  refine ⟨by unfold wallW Aux.W; fun_prop, ?_⟩
  rw [W,← lineJet]
  congr 1
  funext y
  simp only [Term.val_sub,Term.val_mul,x,d,Term.val_real,val_datum,
    data_c,data_e,wallW,Aux.W]
  ring

private theorem hT : Local Aux.T wallT := by
  have h := (local_const Data.t0).plus
    (hx.prod ((hx.prod hx).quadratic Data.t1 Data.t3 Data.t5))
  apply h.rename
  intro x
  unfold Aux.T
  ring

private theorem hF : Local Dyadic.ChordForm.wallF wallF := by
  have h1 := (hz.quadratic Data.a0 Data.a1 Data.a2).prod hw
  have h2 := (hz.quadratic Data.a3 Data.a4 Data.a5).prod hu
  have num := ((local_const Data.m).prod
    ((h1.minus h2).minus ((local_const Data.g).prod hk))).minus hT
  have den : constantCoeff (toSeries Q*toSeries K) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero Qpos.ne' Kpos.ne'
  exact num.divide (hz.prod hk) den

theorem jet_wallF : jet (fun y => Dyadic.ChordForm.wallF (ξ+y)) = wallF := hF.eq

theorem jet_F : jet (fun y => Ffunction (ξ+y)) = diff wallF := hF.differentiated.eq

private theorem hH (a b c : ℝ) :
    Local (fun x => Dyadic.ChordForm.H a b c (Z x)) (wallH a b c) :=
  hz.quadratic (((Data.m:ℝ)-1)*a) ((Data.m:ℝ)*b) (((Data.m:ℝ)+3/2)*c)

private theorem sideJet {f : ℝ → ℝ} {s : PS} (hf : Local f s) (hs : constantCoeff s ≠ 0)
    (a b c : ℝ) (neg : Bool) (l : ℕ) :
    Local (fun x => (-2*x)/(Z x^2*k x) *
      (Dyadic.ChordForm.H a b c (Z x) * f x * (k x / (signedDelta neg * (f x)^2))^l))
      (wallSide a b c s neg l) := by
  have hd : signedDelta neg ≠ 0 := by
    unfold signedDelta
    split_ifs <;> simp [Dyadic.ChordForm.delta_pos.ne']
  have hd' : constantCoeff (C (signedDelta neg)*(s*s)) ≠ 0 := by
    simp only [map_mul, PowerSeries.constantCoeff_C]
    exact mul_ne_zero hd (mul_ne_zero hs hs)
  have he : constantCoeff (toSeries Q*(toSeries Q*toSeries K)) ≠ 0 := by
    rw [map_mul,map_mul]
    exact mul_ne_zero Qpos.ne' (mul_ne_zero Qpos.ne' Kpos.ne')
  have h := (((hz.differentiated.prod (hH a b c)).prod hf).divide (hz.prod (hz.prod hk)) he).prod
    ((hk.divide ((local_const (signedDelta neg)).prod (hf.prod hf)) hd').pow l)
  apply h.rename
  intro x
  rw [(Dyadic.ChordForm.wall_Q_deriv x).deriv, pow_two, pow_two, ← mul_assoc (Z x)]
  ring

theorem jet_B (l : ℕ) : jet (fun y => Bfunction l (ξ+y)) = wallB l := by
  have h1 := sideJet hw UWsign.2.ne Data.a0 Data.a1 Data.a2 true l
  have h2 := sideJet hu UWsign.1.ne' Data.a3 Data.a4 Data.a5 false l
  have h : Local (Bfunction l) (wallB l) := by
    apply (h1.minus h2).rename
    intro x
    simp only [Bfunction,signedDelta,if_true,Bool.false_eq_true,if_false,
      Dyadic.ChordForm.H₁,Dyadic.ChordForm.H₂,mul_sub]
  exact h.eq


end
end ChordFormula
