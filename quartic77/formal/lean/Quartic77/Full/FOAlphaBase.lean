import Quartic77.Full.FOAxes
import Quartic77.Full.FOClear

/-! # Angular and transverse coefficients of the physical one-form -/
namespace Full77
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
local notation "m" => Chart.m

theorem coord_dir (r : Rays) (i : Bool) (t h : ℝ) :
    Aux.U (r.dx i t h) (r.dy i t h) = r.du i t h ∧
    Aux.W (r.dx i t h) (r.dy i t h) = r.dw i t h := by
  unfold Rays.dx Rays.dy Aux.U Aux.W
  change c*(_+_)-e*(_+_)=_ ∧ e*(_+_)+c*(_+_)=_
  constructor
  · linear_combination r.du i t h*rot
  · linear_combination r.dw i t h*rot

theorem omega_eq (u w i j : ℝ) :
    Aux.omega u w i j = ou u w*i+ow u w*j-(Data.g:ℝ)*Aux.dK u w i j := by
  unfold Aux.omega ou ow Aux.dQ
  ring

private theorem norm_id (z k a b u v l T n s j E g M : ℝ)
    (hz : z ≠ 0) (hk : k ≠ 0) (hm : M ≠ 0) (hf : 1+E*(u/k) ≠ 0) :
    (k+E*u)*a+1/M*z*(b+E*v)+E*z*(k+E*u)*l-E*g*(n+E*s+E*j+E*T*l) =
    (z*k)*(1+E*(u/k))*(a/z+b/k/M-E*
      (g*(n/(z*k)+E*((s/(z*k)+(j+T*l)/(z*k)-u/k*(n/(z*k)))/(1+E*(u/k))))-
        (l+((v-u/k*b)/k)/(M*(1+E*(u/k)))))) := by
  have he : k+E*u ≠ 0 := by
    rw [show k+E*u = k*(1+E*(u/k)) by field_simp]
    exact mul_ne_zero hk hf
  field_simp
  ring

theorem alpha_coeff (i : Bool) (t : ℝ) {h : ℝ} (hh : h ∈ strip) (hf : factor true t h ≠ 0) :
    Aux.alpha (x t h) (y t h) (ang.dx i t h) (ang.dy i t h) =
      ang.ab t h*factor true t h*(tag i-eps*drive i true t h) := by
  have hq := (ang_good.Q_pos t (strip_band hh)).ne'
  have hk := (ang_good.K_pos t (strip_band hh)).ne'
  have hm : ang.mu i t h = Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h)/ang.ab t h := by
    rw [omega_eq,sub_div]
    rfl
  have hn : (Data.nu:ℝ) = 1/m := by simp only [Data.nu,Rat.cast_div,Rat.cast_one,Chart.m]
  rw [←ang_good.height_dir t (strip_band hh) i]
  simp only [drive,extra,move,hm,Aux.alpha,hn]
  rw [show Aux.U (x t h) (y t h) = U t h from ang.Uid t h,
    show Aux.W (x t h) (y t h) = W t h from ang.Wid t h,(coord_dir ang i t h).1,(coord_dir ang i t h).2]
  have he := norm_id (Q t h) (K t h) (ang.dq i t h) (ang.dk i t h) (Aux.shift (U t h) (W t h))
    (Aux.shift (ang.du i t h) (ang.dw i t h)) (ang.ell i t h) (Aux.T (x t h))
    (Aux.omega (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.correction (U t h) (W t h) (ang.du i t h) (ang.dw i t h))
    (Aux.b (x t h)*ang.dx i t h) eps gamma m hq hk Chart.m_pos.ne' hf
  rw [show (Data.eps:ℝ)*Aux.b (x t h)*ang.dx i t h=eps*(Aux.b (x t h)*ang.dx i t h)
      from mul_assoc _ _ _]
  exact he

end
end Full77
