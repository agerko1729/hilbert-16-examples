import Quartic77.Upper.TauHeight
import Quartic77.Upper.TouchAlpha
import Quartic77.Upper.TouchBound

/-! Small horizontal drift near the stationary chord point. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open Quartic77.Upper.Clear (dec dec_pos dec_le small dec_mul)
open Quartic77.Upper.Tau (Near)
local infixl:65 " ⊕ᵈ " => Duo.plus
local infixl:65 " ⊖ᵈ " => Duo.minus
local infixl:70 " ⊗ᵈ " => Duo.prod

def Fx (x y : ℝ) :=
  Chart.m*x*Chart.K x y+Chart.Q x y*(p*c*Aux.U x y+q*e*Aux.W x y)
theorem Fx0 : Fx xi (-d) = 0 := by
  have ht := Quartic77.Fixed.Dyadic.Contact.xi_stationary
  change Chart.m*xi*Aux.K U0 W0+Aux.Q U0 W0*(p*c*(c*xi-e*(-d))+q*e*(e*xi+c*(-d)))=0 at ht
  exact ht

variable (t : ℝ) {h : ℝ} (hh : h ∈ band)
include hh
local notation "X" => x t h
local notation "Y" => y t h

theorem drift : Chart.m*ang.ab t h*ang.dy false t h = 2*jac t h*Fx X Y := by
  have hq : Q t h ≠ 0 := (ang_good.Q_pos t hh).ne'
  have hk : K t h ≠ 0 := (ang_good.K_pos t hh).ne'
  have hv := horizontal t hh
  rw [Fx,qxy,kxy,show Aux.U X Y=U t h from ang.Uid t h,show Aux.W X Y=W t h from ang.Wid t h,
    show ang.ab t h=Q t h*K t h from rfl,Rays.dy,hv.1,hv.2,fw,fu,
    show X=c*U t h+e*W t h from rfl]
  field_simp [Chart.m_pos.ne']
  ring

theorem height_eq : Full77.Upper.height X Y=h := by
  unfold Full77.Upper.height
  rw [qxy,kxy]
  have hl := ang_good.height t hh
  change Real.log (Q t h)+Real.log (K t h)/Chart.m = Chart.T+h at hl
  linarith only [hl]

variable (hl : 0 < L t h) (hu : L t h ≤ dec 2400) (hv : |h| ≤ dec 3999)
include hl hu hv

theorem distance : |X-xi| ≤ dec 1100 ∧ |Y-(-d)| ≤ dec 1100 := by
  have ha : 0 < Chart.Q X Y := by rw [qxy];exact ang_good.Q_pos t hh
  have hb : 0 < Chart.K X Y := by rw [kxy];exact ang_good.K_pos t hh
  have hx := Full77.Upper.Clearance.plane X Y ha hb
  change Full77.Upper.height X Y ≤ max (L t h) 0 - ((X-xi)^2+(L t h)^2) at hx
  rw [height_eq t hh,max_eq_left hl.le] at hx
  have hd : dec 3999 ≤ dec 2400 := dec_le (by decide)
  have he : (10:ℝ)^1*dec 2400 ≤ (dec 1100)^2 := by rw [←dec_mul];exact small (by decide)
  constructor
  · nlinarith only [hx,hu,(abs_le.mp hv).1,hd,he,dec_pos 1100,sq_abs (X-xi),sq_nonneg (L t h),dec_pos 2400]
  · rw [sub_neg_eq_add,show Y+d = L t h from rfl,abs_of_pos hl]
    exact hu.trans (dec_le (by decide))

theorem box : Near X Y := by
  obtain ⟨a,b⟩ := distance t hh hl hu hv
  rw [sub_neg_eq_add] at b
  exact ⟨a.trans (dec_le (by decide)),b.trans (dec_le (by decide))⟩

theorem small_fx : |Fx X Y| ≤ dec 1060 := by
  obtain ⟨a,b⟩ := distance t hh hl hu hv
  have hz := (disk t hh)
  change X^2+Y^2 ≤ 3 at hz
  let D := |dec 1100 - 0|
  have de : D = dec 1100 := by simp [D,abs_of_pos (dec_pos 1100)]
  have u : Duo D 1 X xi := by
    rw [de]
    refine ⟨?_,?_,by linarith only [a,dec_pos 1100]⟩
    · nlinarith only [hz,sq_abs X,sq_nonneg Y]
    · rw [abs_le]
      obtain ⟨hr,hs⟩ := Quartic77.Fixed.Dyadic.ChordForm.xi_range
      change (1:ℝ)/1000 < xi at hr
      change xi < (1:ℝ)/200 at hs
      constructor <;> linarith only [hr,hs]
  have w' : Duo D 1 Y (-d) := by
    rw [de]
    refine ⟨?_,?_,by linarith only [b,dec_pos 1100]⟩
    · nlinarith only [hz,sq_abs Y,sq_nonneg X]
    · rw [abs_le];constructor <;> linarith only [d_bounds.1,d_bounds.2]
  have V₁ : Duo D 3 (Aux.U X Y) U0 := Const.bc ⊗ᵈ u ⊖ᵈ Const.be ⊗ᵈ w'
  have V₂ : Duo D 3 (Aux.W X Y) W0 := Const.be ⊗ᵈ u ⊕ᵈ Const.bc ⊗ᵈ w'
  have hz₁ : Duo D 9 (Chart.Q X Y) (Chart.Q xi (-d)) := Const.one ⊖ᵈ V₁.sq ⊖ᵈ V₂.sq
  have hz₂ : Duo D 12 (Chart.K X Y) (Chart.K xi (-d)) := Const.one ⊖ᵈ Const.bp ⊗ᵈ V₁.sq ⊖ᵈ Const.bq ⊗ᵈ V₂.sq
  have ho : Duo D 20 (Fx X Y) (Fx xi (-d)) :=
    Const.bm ⊗ᵈ u ⊗ᵈ hz₂ ⊕ᵈ hz₁ ⊗ᵈ (Const.bp ⊗ᵈ Const.bc ⊗ᵈ V₁ ⊕ᵈ Const.bq ⊗ᵈ Const.be ⊗ᵈ V₂)
  have := ho.sub
  rw [Fx0,sub_zero,de] at this
  exact this.trans (small (by decide))

theorem drift_size : |ang.dy false t h| ≤ dec 1050 := by
  have a := congrArg abs (drift t hh)
  have hr : 1 ≤ Chart.m*ang.ab t h := by rw [Chart.m_eq];linarith only [(ranges t hh).1]
  have hj := jac_b t hh
  rw [abs_mul,abs_mul (2*_),abs_of_pos (by linarith only [hr]),
    abs_of_pos (show 0 < 2*jac t h by linarith only [hj.1])] at a
  have b := mul_le_mul (show 2*jac t h ≤ 10^5 by linarith only [hj.2])
    (small_fx t hh hl hu hv) (abs_nonneg _) (by positivity)
  exact (le_mul_of_one_le_left (abs_nonneg _) hr).trans (a.le.trans (b.trans (small (by decide))))

omit hl hv in
theorem rise_size : 1/10^5 ≤ ang.dy true t h := by
  have hx : -Y ≥ 1/5 := by
    have a : Y+d ≤ dec 2 := hu.trans (dec_le (by decide))
    norm_num [dec] at a
    linarith only [a,d_bounds.1]
  rw [rise t hh]
  have a := (rad_b t hh).1
  linarith only [mul_le_mul a hx (by norm_num) (show 0 ≤ rad t h by linarith only [a])]

end
end Full77.Touch
