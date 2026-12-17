import Quartic77.Upper.Full.Gauge
import Quartic77.Upper.Full.Integral

/-! Eliminate the radial derivative in the singular factor.  The resulting
polynomial numerator vanishes exactly at the contact. -/
namespace Full77.Upper
open CertReal Quartic77.Fixed
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

section
variable {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 5]
variable (k : Coeff α)
def normal (t i v : α) :=
  2*k.den t v*k.Yd t i v 0-k.Y t 1*k.turn t i v 0
def folded (Q K D den N common pole p q i w V ρ Fd : α) :=
  Q*(K*K)*D*den*(p*q*Fd+i*w*V*ρ*(p+q)) -
    (2*D*den*common + K*N*pole)*p*q
def numerator (t i v vd A Ad b w V ρ β Fd : α) :=
  folded (k.Q t v) (k.K t v) (k.D t v) (k.den t v) (normal k t i v)
    (k.common t i v vd A Ad) (k.pole t v A b)
    (Coeff.D1 t w β ρ) (Coeff.D2 t w β ρ) i w V ρ Fd
end

theorem normal_eq (t i v vd : ℝ) :
    normal coeff t i v = 2*coeff.den t v*coeff.Yd t i v vd-coeff.Y t 1*coeff.turn t i v vd := by
  unfold normal Coeff.Yd Coeff.Wd Coeff.Ud Coeff.turn Coeff.Y Coeff.U Coeff.W
  ring

theorem numerator_true (P : Box) (k : Label) (j w : ℝ) (hw : H w∈band) :
    numerator coeff (P.t j) P.i (trueLam P j w) (trueLd P j w) (trueA P j w) (trueAd P j w)
      (k.b w) w (k.V w) (k.ρ w) (k.β w) (d1 P.F j w) =
    coeff.den (P.t j) (trueLam P j w)*exactScore P k j w := by
  have he : coeff.turn (P.t j) P.i (trueLam P j w) (trueLd P j w) = 0 := turn_true _ _ hw
  unfold numerator folded exactScore Coeff.score
  rw [normal_eq _ _ _ (trueLd P j w), he]
  simp only [mul_zero,sub_zero,Coeff.sq]
  ring

theorem contact_D : coeff.D 0 1 = 0 := by
  have ha : c*W0-e*U0 = -d := by
    unfold U0 W0 Aux.U Aux.W
    linear_combination -d*rot
  simp only [Coeff.D,Coeff.Y,Coeff.U,Coeff.W,Coeff.B1,Coeff.B2,Coeff.sq,coeff,
    mul_zero,sub_zero,add_zero,mul_one,one_mul]
  rw [ha];ring

theorem contact_N (i : ℝ) : normal coeff 0 i 1 = 0 := by
  have hp : c*U0+e*W0 = xi := by
    unfold U0 W0 Aux.U Aux.W
    linear_combination xi*rot
  have hs := Quartic77.Fixed.Dyadic.Contact.xi_stationary
  change Chart.m*xi*Aux.K U0 W0+Aux.Q U0 W0*(p*c*U0+q*e*W0)=0 at hs
  rw [←hp] at hs
  have h : normal coeff 0 i 1 = 4*i*J0*
      (Chart.m*(c*U0+e*W0)*Aux.K U0 W0+Aux.Q U0 W0*(p*c*U0+q*e*W0)) := by
    simp only [normal,Coeff.Yd,Coeff.Wd,Coeff.Ud,Coeff.turn,Coeff.den,Coeff.Jd,Coeff.Ld,
      Coeff.Y,Coeff.U,Coeff.W,Coeff.K,Coeff.Q,Coeff.J,Coeff.L,Coeff.B1d,Coeff.B2d,
      Coeff.B1,Coeff.B2,Coeff.sq,coeff,
      mul_zero,sub_zero,add_zero,mul_one,one_mul,zero_mul,zero_add,zero_sub]
    unfold Aux.Q Aux.K J0
    ring
  rw [h,hs,mul_zero]

theorem Near.normal {t i v u κ : ℝ} (r : Near κ t i v u) :
    Pair κ (10^10) (normal coeff t i v) (normal coeff t i u) := by
  have hd := r.cn (show |(0:ℝ)| ≤ 6 by norm_num)
  have hv : Near κ t i 1 1 := ⟨r.x,r.y,r.cn (by norm_num)⟩
  have hs := (r.denm.scale two_abs).mul hd
  have ht := (r.km.scale (ArcSize.prod m_abs (Jd_abs r.x r.y))).add (r.qm.scale (Ld_abs r.x r.y))
  have h₁ := (r.denm.scale two_abs).mul (r.ydm hd)
  have h₂ := hv.ym.mul (hs.add (r.radius.mul ht))
  exact (h₁.sub h₂).mono (by norm_num)

end
end Full77.Upper
