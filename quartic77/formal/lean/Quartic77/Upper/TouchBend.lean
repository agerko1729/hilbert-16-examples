import Quartic77.Upper.TouchSmooth
import Quartic77.Upper.TouchEstimate
import Quartic77.Upper.TauKappaEval

/-! Verified negative angular derivative in the contact rectangle. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Bound
open Const
local infixl:65 " ⊕ᵈ " => Duo.plus
local infixl:65 " ⊖ᵈ " => Duo.minus
local infixl:70 " ⊗ᵈ " => Duo.prod
variable (t : ℝ) {h k : ℝ} (hh : h ∈ band) (hk : k ∈ band)
include hh hk

theorem bka : Duo |h-k| 187 (ka t h) (ka t k) := by
  simp only [ka,div_eq_mul_inv,←inv_pow]
  exact cur t hh hk ⊕ᵈ bg ⊗ᵈ bm ⊗ᵈ dq t hh hk false ⊗ᵈ (qi t hh hk).sq ⊖ᵈ (tp t hh hk ⊗ᵈ dx t hh hk false ⊗ᵈ ab t hh hk ⊖ᵈ bt t hh hk ⊗ᵈ (dq t hh hk false ⊗ᵈ bK t hh hk ⊕ᵈ bQ t hh hk ⊗ᵈ dk t hh hk false)) ⊗ᵈ (abi t hh hk).sq

end Bound
variable (t : ℝ) {h : ℝ} (hh : h ∈ band)
include hh
theorem vertK : |d2 κ t h| ≤ 10^152 :=
  Duo.slope hh (fun _ hk => Bound.kap t hk hh)

open Quartic77.Upper
open Clear (tp dec)
local notation "X" => x t h
local notation "Y" => y t h
local notation "u" => U t h
local notation "w'" => W t h
local notation "A" => Chart.m*ang.ab t h
local notation "I'" => Tau.Term.val false X Y Tau.i
local notation "J'" => Tau.Term.val false X Y Tau.j

theorem IJ : I' = A*fw t h ∧ J' = -A*fu t h := by
  rw [Tau.i_eq,Tau.j_eq,qxy,kxy,show Aux.U X Y=u from ang.Uid t h,show Aux.W X Y=w' from ang.Wid t h]
  have hg : Q t h ≠ 0 := (ang_good.Q_pos t hh).ne'
  have hk : K t h ≠ 0 := (ang_good.K_pos t hh).ne'
  rw [fw,fu,show ang.ab t h = Q t h*K t h from rfl]
  constructor <;> field_simp [Chart.m_pos.ne']

theorem bend : (Chart.m*(ang.ab t h)^3)*ka t h =
    jac t h*Tau.Term.val false X Y Tau.kappa := by
  have hv := horizontal t hh
  have hj := IJ t hh
  have hq : (ang.ab t h)^2 = (Q t h)^2*(K t h)^2 := mul_pow _ _ _
  have hu : Q t h ≠ 0 := (ang_good.Q_pos t hh).ne'
  have hb := (ang_good.ab_pos t hh).ne'
  have he : (ang.ab t h)^2*ka t h =
      jac t h * curl u w' + (Data.g:ℝ)*Chart.m*(K t h)^2*ang.dq false t h -
        tp X*ang.dx false t h*ang.ab t h +
        Aux.T X*(ang.dq false t h*K t h+Q t h*ang.dk false t h) := by
    rw [ka,ang_good.cur_eq t hh,turn t hh]
    change _*(jac t h*curl u w'/_+_-_)=_
    field_simp
    linear_combination (Data.g:ℝ)*Chart.m*ang.dq false t h*hq
  rw [show Chart.m*(ang.ab t h)^3*ka t h=A*((ang.ab t h)^2*ka t h) by ring,he,
    Tau.kappa_eq,qxy,kxy,show Aux.U X Y=u from ang.Uid t h,show Aux.W X Y=w' from ang.Wid t h,
    hj.1,hj.2,←show ang.ab t h = Q t h*K t h from rfl]
  simp only [Rays.dq,Rays.dk,Rays.dx,Aux.dQ,Aux.dK,hv.1,hv.2,U,W]
  ring

theorem ka_negative (hn : Tau.Near X Y) : ka t h ≤ -dec 324 := by
  have hp : 0 < Chart.m*(ang.ab t h)^3 :=
    mul_pos Chart.m_pos (pow_pos (ang_good.ab_pos t hh) _)
  have hv : Chart.m*(ang.ab t h)^3 ≤ 10^4 := by
    have hb := pow_le_pow_left₀ (ang_good.ab_pos t hh).le (ranges t hh).2.1 3
    rw [Chart.m_eq];linarith only [hb]
  apply le_of_mul_le_mul_left _ hp
  rw [bend t hh]
  have hg := jac_b t hh
  have hz : 0 ≤ jac t h := (le_trans (by norm_num) hg.1)
  have h₁ := mul_le_mul_of_nonneg_left (hn.kappa_neg false) hz
  have h₂ := mul_le_mul_of_nonneg_right hg.1 (Clear.dec_pos 316).le
  have h₃ := mul_le_mul_of_nonneg_right hv (Clear.dec_pos 324).le
  have h₄ : 10^8*dec 324 ≤ dec 316 := Clear.small (by decide)
  linarith only [h₁,h₂,h₃,h₄]

end
end Full77.Touch
