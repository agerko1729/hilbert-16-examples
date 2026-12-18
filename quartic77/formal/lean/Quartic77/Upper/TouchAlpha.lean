import Quartic77.Upper.TouchCoords
import Quartic77.Full.FOAlphaBase

/-! Isolate the singular differential before expanding the angular rate. -/
namespace Full77.Touch
open Quartic77.Fixed Set Filter Function MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
local notation "m" => Chart.m
def w (t h : ℝ) := Aux.T (x t h)/ang.ab t h
def κ (t h : ℝ) := gauge t h-w t h
def Z (t h : ℝ) := Real.log (L t h)+ang.shift t h/m-gamma*I t h
def bias (t h : ℝ) := ang.shift t h-gamma*w t h
def v (i : Bool) (t h : ℝ) := ang.mu i t h-ang.ds i t h/(gamma*m)-w t h*tag i
def P (i : Bool) (t h : ℝ) := ang.corr i t h+Aux.b (x t h)*ang.dx i t h/ang.ab t h
def χ (i : Bool) (t h : ℝ) := P i t h-bias t h*v i t h
def r (t h : ℝ) := 1+eps*bias t h
def b (t h : ℝ) := 1-sigma*κ t h
def G (t h : ℝ) := h+eps*Z t h/b t h
def Φ (t h : ℝ) := κ t h*Z t h+(ang.shift t h)^2/(2*gamma*m)
def H (i : Bool) (t h : ℝ) := sigma*(v i t h+eps*P i t h)
def N (t h : ℝ) := L t h*H false t h-r t h*eps*ang.dy false t h
def V (t h : ℝ) := L t h*(r t h-H true t h)+r t h*eps*ang.dy true t h

theorem gp : 0 < gamma := by
  change 0 < (Data.gamma:ℝ)
  exact_mod_cast ((by norm_num : (0:ℚ) < 1/2).trans Data.gamma_bounds.1)
theorem sig_eq : sigma = eps*gamma := rfl

private theorem norm_id (z k a' b' u v' l T n s j E g M : ℝ)
    (hz : z ≠ 0) (hk : k ≠ 0) (hm : M ≠ 0) (hg : g ≠ 0) :
    (k+E*u)*a'+1/M*z*(b'+E*v')+E*z*(k+E*u)*l-E*g*(n+E*s+E*j+E*T*l) =
    (z*k)*((1+E*(u/k-g*(T/(z*k))))*(a'/z+b'/k/M+E*l)-
      E*g*(n/(z*k)-((v'-u/k*b')/k)/(g*M)-(T/(z*k))*(a'/z+b'/k/M)+
        E*(s/(z*k)+j/(z*k)))) := by
  field_simp
  ring

theorem coeff (i : Bool) (t : ℝ) {h : ℝ} (hh : h ∈ band) :
    Aux.alpha (x t h) (y t h) (ang.dx i t h) (ang.dy i t h) =
      ang.ab t h*(r t h*(tag i+eps*ang.ell i t h)-sigma*(v i t h+eps*P i t h)) := by
  have hq := (ang_good.Q_pos t hh).ne'
  have hk := (ang_good.K_pos t hh).ne'
  have hm : ang.mu i t h = Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h)/ang.ab t h := by
    rw [omega_eq,sub_div]
    rfl
  have hn : (Data.nu:ℝ) = 1/m := by simp only [Data.nu,Rat.cast_div,Rat.cast_one,Chart.m]
  simp only [r,bias,w,v,P,←ang_good.height_dir t hh i,hm,Aux.alpha,hn]
  rw [show Aux.U (x t h) (y t h) = U t h from ang.Uid t h,
    show Aux.W (x t h) (y t h) = W t h from ang.Wid t h,(coord_dir ang i t h).1,(coord_dir ang i t h).2]
  have he := norm_id (Q t h) (K t h) (ang.dq i t h) (ang.dk i t h) (Aux.shift (U t h) (W t h))
    (Aux.shift (ang.du i t h) (ang.dw i t h)) (ang.ell i t h) (Aux.T (x t h))
    (Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.correction (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.b (x t h)*ang.dx i t h) eps gamma m hq hk Chart.m_pos.ne' gp.ne'
  rw [show (Data.eps:ℝ)*Aux.b (x t h)*ang.dx i t h=eps*(Aux.b (x t h)*ang.dx i t h)
      from mul_assoc _ _ _]
  exact he

end
end Full77.Touch
