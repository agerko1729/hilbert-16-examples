import Quartic77.Upper.Full.Open
import Quartic77.Full.FOPeriod

namespace Whole77
export Full77 (step part ou ow curl prim part_smooth parts_swap tag cut atV row
  cut_self row_self part_has via_row phase_der phase_der_pos phase_left phase_right prim_half)
end Whole77

/-! # Pullback of the full-oval form and its periodic gauge -/
namespace Whole77
open Quartic77.Fixed
noncomputable section
set_option autoImplicit false

namespace Rays
variable (r : Rays)
def du (i : Bool) := part i r.U
def dw (i : Bool) := part i r.W
def dx (i : Bool) (t h : ℝ) := c*r.du i t h+e*r.dw i t h
def dy (i : Bool) (t h : ℝ) := -e*r.du i t h+c*r.dw i t h
def dq (i : Bool) (t h : ℝ) := Aux.dQ (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)
def dk (i : Bool) (t h : ℝ) := Aux.dK (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)
def ab (t h : ℝ) := r.Q t h*r.K t h
def ell (i : Bool) (t h : ℝ) := r.dy i t h / Aux.L (r.y t h)
def shift (t h : ℝ) := Aux.shift (r.U t h) (r.W t h) / r.K t h
def ds (i : Bool) (t h : ℝ) :=
  (Aux.shift (r.du i t h) (r.dw i t h) - r.shift t h*r.dk i t h)/r.K t h
def ev (t h : ℝ) := -(Data.g:ℝ)*Chart.m/r.Q t h
def n (i : Bool) (t h : ℝ) :=
  (ou (r.U t h) (r.W t h)*r.du i t h+ow (r.U t h) (r.W t h)*r.dw i t h)/r.ab t h
def mu (i : Bool) (t h : ℝ) := r.n i t h-(Data.g:ℝ)*r.dk i t h/r.ab t h
def corr (i : Bool) (t h : ℝ) := Aux.correction (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h)/r.ab t h
def det (t : ℝ) := r.B₁ t*deriv r.B₂ t-r.B₂ t*deriv r.B₁ t
def cur (t h : ℝ) := Chart.m*r.det t*curl (r.U t h) (r.W t h)/(2*r.ab t h*r.den t h)
def te (t h : ℝ) := (Data.t0:ℝ)/r.ab t h-r.ev t h
def tor (t h : ℝ) := (Aux.T (r.x t h)-(Data.t0:ℝ))/r.ab t h
def common (t h v : ℝ) := 2*(r.corr false t h+
  (gamma*v-r.shift t h)*r.n false t h+r.shift t h*r.cur t h/Chart.m)
def pair (t h v : ℝ) := r.common t h v +
  (r.te t h+r.tor t h-v)*r.dy false t h/(d+r.y t h) -
  (r.te t h-r.tor t h+v)*r.dy false t h/(d-r.y t h)
end Rays

def odd := prim ang.cur
def gauge (t h : ℝ) := odd t h+ang.ev t h
def I (t h : ℝ) := prim (ang.n false) t h+ang.ev t h
def E (t h : ℝ) :=
  h+Real.log (1+eps*ang.shift t h)/Chart.m+eps*Real.log (Aux.L (y t h))-sigma*I t h

def factor (b : Bool) (t h : ℝ) := 1+step b*ang.shift t h
def move (i b : Bool) (t h : ℝ) := ang.ell i t h+ang.ds i t h/(Chart.m*factor b t h)
def extra (i b : Bool) (t h : ℝ) :=
  (ang.corr i t h+(Aux.b (x t h)*ang.dx i t h+Aux.T (x t h)*ang.ell i t h)/ang.ab t h-
    ang.shift t h*ang.mu i t h)/factor b t h
def drive (i b : Bool) (t h : ℝ) :=
  gamma*(ang.mu i t h+step b*extra i b t h)-move i b t h
def denom (b : Bool) (t h : ℝ) := 1-step b*drive true b t h
def D (b : Bool) (t h : ℝ) := drive false b t h/denom b t h
def F (b : Bool) (t h : ℝ) := extra false b t h+(gauge t h+step b*extra true b t h)*D b t h

def A (t h : ℝ) := odd (phase t) h
def density (t h : ℝ) := rat.pair t h (A t h)
def period (h : ℝ) := ∫ t in (-1:ℝ)..1, density t h

end
end Whole77

/-! # Calculus for the angular and transverse partial derivatives -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function Set Filter
open scoped Topology
set_option autoImplicit false
variable {h : ℝ}
namespace Rays.Regular
variable {r : Rays} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem du_has (i : Bool) : HasDerivAt (row i t h r.U) (r.du i t h) (atV i t h) :=
  part_has i ((G.U_smooth t hh).differentiableAt (by norm_num))
theorem dw_has (i : Bool) : HasDerivAt (row i t h r.W) (r.dw i t h) (atV i t h) :=
  part_has i ((G.W_smooth t hh).differentiableAt (by norm_num))
theorem dy_has (i : Bool) : HasDerivAt (row i t h r.y) (r.dy i t h) (atV i t h) :=
  ((G.du_has t hh i).const_mul (-e)).add ((G.dw_has t hh i).const_mul c)
theorem dq_has (i : Bool) : HasDerivAt (row i t h r.Q) (r.dq i t h) (atV i t h) := by
  apply ((((G.du_has t hh i).pow 2).const_sub 1).sub ((G.dw_has t hh i).pow 2)).congr_deriv
  simp only [row_self,dq,Aux.dQ]
  ring
theorem dk_has (i : Bool) : HasDerivAt (row i t h r.K) (r.dk i t h) (atV i t h) := by
  apply (((((G.du_has t hh i).pow 2).const_mul p).const_sub 1).sub
    (((G.dw_has t hh i).pow 2).const_mul q)).congr_deriv
  simp only [row_self,dk,Aux.dK,p,q]
  ring

theorem height_dir (i : Bool) : r.dq i t h / r.Q t h + r.dk i t h / r.K t h / Chart.m = tag i := by
  have hd := ((G.dq_has t hh i).log (by rw [row_self]; exact (G.Q_pos t hh).ne')).add
    (((G.dk_has t hh i).log (by rw [row_self]; exact (G.K_pos t hh).ne')).div_const Chart.m)
  have hv : HasDerivAt (fun s => Chart.T+(cut i t h s).2) (tag i) (atV i t h) := by
    cases i
    · exact hasDerivAt_const t (Chart.T+h)
    · exact (hasDerivAt_id' h).const_add _
  have he : ∀ᶠ s in 𝓝 (atV i t h), (cut i t h s).2 ∈ band := by
    cases i
    · exact Eventually.of_forall (fun _ => hh)
    · exact isOpen_Ioo.mem_nhds hh
  have hd' := hd.congr_of_eventuallyEq (f₁:=fun s => Chart.T+(cut i t h s).2)
    (he.mono (fun s hs => (G.height (cut i t h s).1 hs).symm))
  simpa only [row_self] using hd'.unique hv

end Rays.Regular
end
end Whole77

namespace Whole77
open Function Filter
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

private theorem ah1 (t : ℝ) : ang.B₁ (t+Real.pi) = -ang.B₁ t := by
  dsimp only [ang]
  rw [Real.sin_add_pi,Real.cos_add_pi]
  ring
private theorem ah2 (t : ℝ) : ang.B₂ (t+Real.pi) = -ang.B₂ t := by
  dsimp only [ang]
  rw [Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem lam_half (t h : ℝ) : ang.lam (t+Real.pi) h = ang.lam t h := by
  simp only [Rays.lam,Rays.C,Rays.J,Rays.L,ah1,ah2,neg_sq]

theorem U_half (t h : ℝ) : U (t+Real.pi) h = -U t h := by
  unfold U Rays.U
  rw [lam_half,ah1,mul_neg]
theorem W_half (t h : ℝ) : W (t+Real.pi) h = -W t h := by
  unfold W Rays.W
  rw [lam_half,ah2,mul_neg]
theorem x_half (t h : ℝ) : x (t+Real.pi) h = -x t h := by
  change c*U _ _+e*W _ _ = -(c*U _ _+e*W _ _)
  rw [U_half,W_half]
  ring
theorem y_half (t h : ℝ) : y (t+Real.pi) h = -y t h := by
  change (-e)*U _ _+c*W _ _ = -((-e)*U _ _+c*W _ _)
  rw [U_half,W_half]
  ring

theorem U_half_1 (t : ℝ) (hh : h ∈ band) : d1 U (t+Real.pi) h = -d1 U t h := by
  have ha (s : ℝ) := d1_has ((ang_good.U_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => U (s+Real.pi) h) (d1 U (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [U_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem U_half_2 (t : ℝ) (hh : h ∈ band) : d2 U (t+Real.pi) h = -d2 U t h := by
  have ha := d2_has ((ang_good.U_smooth t hh).differentiableAt (by norm_num))
  change deriv (U (t+Real.pi)) h = _
  rw [show U (t+Real.pi) = -(U t) from funext (U_half t)]
  exact ha.neg.deriv

theorem W_half_1 (t : ℝ) (hh : h ∈ band) : d1 W (t+Real.pi) h = -d1 W t h := by
  have ha (s : ℝ) := d1_has ((ang_good.W_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => W (s+Real.pi) h) (d1 W (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [W_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem W_half_2 (t : ℝ) (hh : h ∈ band) : d2 W (t+Real.pi) h = -d2 W t h := by
  have ha := d2_has ((ang_good.W_smooth t hh).differentiableAt (by norm_num))
  change deriv (W (t+Real.pi)) h = _
  rw [show W (t+Real.pi) = -(W t) from funext (W_half t)]
  exact ha.neg.deriv

theorem x_half_1 (t : ℝ) (hh : h ∈ band) : d1 x (t+Real.pi) h = -d1 x t h := by
  have ha (s : ℝ) := d1_has ((ang_good.x_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => x (s+Real.pi) h) (d1 x (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [x_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem x_half_2 (t : ℝ) (hh : h ∈ band) : d2 x (t+Real.pi) h = -d2 x t h := by
  have ha := d2_has ((ang_good.x_smooth t hh).differentiableAt (by norm_num))
  change deriv (x (t+Real.pi)) h = _
  rw [show x (t+Real.pi) = -(x t) from funext (x_half t)]
  exact ha.neg.deriv

theorem y_half_1 (t : ℝ) (hh : h ∈ band) : d1 y (t+Real.pi) h = -d1 y t h := by
  have ha (s : ℝ) := d1_has ((ang_good.y_smooth s hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => y (s+Real.pi) h) (d1 y (t+Real.pi) h*1) t :=
    (ha _).comp t ((hasDerivAt_id t).add_const Real.pi)
  simp only [y_half,mul_one] at hd
  exact hd.unique (ha t).neg

theorem y_half_2 (t : ℝ) (hh : h ∈ band) : d2 y (t+Real.pi) h = -d2 y t h := by
  have ha := d2_has ((ang_good.y_smooth t hh).differentiableAt (by norm_num))
  change deriv (y (t+Real.pi)) h = _
  rw [show y (t+Real.pi) = -(y t) from funext (y_half t)]
  exact ha.neg.deriv
end
end Whole77

/-! # The projective half-chart as an increasing reparametrization of the angular chart -/
namespace Whole77
open Function Filter
noncomputable section
set_option autoImplicit false
variable {h : ℝ}

private theorem sinp (t : ℝ) : Real.sin (phase t)*(1+t^2) = 1-t^2 := by
  rw [phase,Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,
    Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring
private theorem cosp (t : ℝ) : Real.cos (phase t)*(1+t^2) = -2*t := by
  have he : Real.sin (Real.arctan t) = t*Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan,Real.cos_arctan]
    ring
  rw [phase,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,zero_sub,
    Real.sin_two_mul,he]
  have hq := (eq_div_iff (show 1+t^2 ≠ 0 by positivity)).mp (Real.cos_sq_arctan t)
  linear_combination -2*t*hq

private theorem b1 (t : ℝ) : ang.B₁ (phase t)*(1+t^2) = rat.B₁ t := by
  dsimp only [ang,rat]
  linear_combination U0*sinp t+W0*cosp t
private theorem b2 (t : ℝ) : ang.B₂ (phase t)*(1+t^2) = rat.B₂ t := by
  dsimp only [ang,rat]
  linear_combination W0*sinp t-U0*cosp t

theorem C_phase (t : ℝ) : ang.C (phase t) = rat.C t := by
  have hl : rat.L t = ang.L (phase t)*(1+t^2)^2 := by
    unfold Rays.L
    rw [← b1,← b2]
    ring
  rw [Rays.C,Rays.C,hl,ang_J,rat_J,mul_div_mul_right _ _ (by positivity)]

theorem lam_phase (t h : ℝ) : ang.lam (phase t) h = (1+t^2)*rat.lam t h := by
  have hp : 0 < 1+t^2 := by positivity
  have he (v : ℝ) : v/J0 = (1+t^2)^2 * (v/(J0*(1+t^2)^2)) := by
    field_simp [J0_pos.ne']
  rw [Rays.lam,Rays.lam,C_phase,ang_J,rat_J,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]

theorem U_phase (t h : ℝ) : U (phase t) h = rat.U t h := by
  unfold U Rays.U
  rw [lam_phase,← b1]; ring
theorem W_phase (t h : ℝ) : W (phase t) h = rat.W t h := by
  unfold W Rays.W
  rw [lam_phase,← b2]; ring
theorem x_phase (t h : ℝ) : x (phase t) h = rat.x t h := by
  change c*U _ _+e*W _ _ = _
  rw [U_phase,W_phase]; rfl
theorem y_phase (t h : ℝ) : y (phase t) h = rat.y t h := by
  change -e*U _ _+c*W _ _ = _
  rw [U_phase,W_phase]; rfl

theorem U_phase_1 (t : ℝ) (hh : h ∈ band) : d1 U (phase t) h * deriv phase t = d1 rat.U t h := by
  have ha := d1_has ((ang_good.U_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => U (phase s) h) (d1 U (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [U_phase] at hd
  exact hd.deriv.symm

theorem U_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 U (phase t) h = d2 rat.U t h :=
  congrArg (fun f => deriv f h) (funext (U_phase t))

theorem W_phase_1 (t : ℝ) (hh : h ∈ band) : d1 W (phase t) h * deriv phase t = d1 rat.W t h := by
  have ha := d1_has ((ang_good.W_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => W (phase s) h) (d1 W (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [W_phase] at hd
  exact hd.deriv.symm

theorem W_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 W (phase t) h = d2 rat.W t h :=
  congrArg (fun f => deriv f h) (funext (W_phase t))

theorem x_phase_1 (t : ℝ) (hh : h ∈ band) : d1 x (phase t) h * deriv phase t = d1 rat.x t h := by
  have ha := d1_has ((ang_good.x_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => x (phase s) h) (d1 x (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [x_phase] at hd
  exact hd.deriv.symm

theorem x_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 x (phase t) h = d2 rat.x t h :=
  congrArg (fun f => deriv f h) (funext (x_phase t))

theorem y_phase_1 (t : ℝ) (hh : h ∈ band) : d1 y (phase t) h * deriv phase t = d1 rat.y t h := by
  have ha := d1_has ((ang_good.y_smooth (phase t) hh).differentiableAt (by norm_num))
  have hd : HasDerivAt (fun s => y (phase s) h) (d1 y (phase t) h * deriv phase t) t :=
    ha.comp t (phase_der t).differentiableAt.hasDerivAt
  simp only [y_phase] at hd
  exact hd.deriv.symm

theorem y_phase_2 (t : ℝ) (_hh : h ∈ band) : d2 y (phase t) h = d2 rat.y t h :=
  congrArg (fun f => deriv f h) (funext (y_phase t))


end
end Whole77

/-! # Exterior derivative of the odd differential on a full oval -/
namespace Whole77
noncomputable section
open Quartic77.Fixed Function
set_option autoImplicit false

private def os (u w : ℝ) := Aux.Q u w*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)
private def os' (u w i j : ℝ) := Aux.dQ u w i j*((Data.a2:ℝ)*w-(Data.a5:ℝ)*u)+
  Aux.Q u w*((Data.a2:ℝ)*j-(Data.a5:ℝ)*i)
private def ou' (u w i j : ℝ) := os' u w i j*u+os u w*i-
  ((Data.a4:ℝ)+2*(Data.a5:ℝ)*Aux.Q u w)*Aux.dQ u w i j
private def ow' (u w i j : ℝ) := os' u w i j*w+os u w*j+
  ((Data.a1:ℝ)+2*(Data.a2:ℝ)*Aux.Q u w)*Aux.dQ u w i j

private def diff (u w i j s t v b : ℝ) :=
  let Z := Aux.Q u w*Aux.K u w
  let Z' := Aux.dQ u w i j*Aux.K u w+Aux.Q u w*Aux.dK u w i j
  ((ou' u w i j*s+ou u w*v+ow' u w i j*t+ow u w*b)*Z -
    (ou u w*s+ow u w*t)*Z')/Z^2

private theorem diff_sub (u w i j s t v b : ℝ) :
    diff u w i j s t v b-diff u w s t i j v b =
    (i*t-j*s)*curl u w/(Aux.Q u w*Aux.K u w)^2 := by
  unfold diff curl ou' ow' os' Aux.dQ Aux.dK p q
  ring

namespace Rays.Regular
variable {r : Rays} {h : ℝ} (G : r.Regular) (t : ℝ) (hh : h ∈ band)
include G hh

theorem ab_pos : 0 < r.ab t h := mul_pos (G.Q_pos t hh) (G.K_pos t hh)
theorem du_smooth (j : Bool) : ContDiffAt ℝ 1 (uncurry (r.du j)) (t,h) :=
  part_smooth j ((G.U_smooth t hh).of_le (by norm_num))
theorem dw_smooth (j : Bool) : ContDiffAt ℝ 1 (uncurry (r.dw j)) (t,h) :=
  part_smooth j ((G.W_smooth t hh).of_le (by norm_num))

private theorem diff_eq (i j : Bool) : part i (r.n j) t h =
    diff (r.U t h) (r.W t h) (r.du i t h) (r.dw i t h) (r.du j t h) (r.dw j t h)
      (part i (r.du j) t h) (part i (r.dw j) t h) := by
  have u := G.du_has t hh i
  have w := G.dw_has t hh i
  have z := G.dq_has t hh i
  have k := G.dk_has t hh i
  have a := z.mul ((w.const_mul (Data.a2:ℝ)).sub (u.const_mul (Data.a5:ℝ)))
  have b (k l m : ℝ) := ((z.const_mul l).const_add k).add ((z.pow 2).const_mul m)
  have c := (a.mul u).sub (b Data.a3 Data.a4 Data.a5)
  have d := (a.mul w).add (b Data.a0 Data.a1 Data.a2)
  have h1 := c.mul (part_has i (G.du_smooth t hh j).differentiableAt_one)
  have h2 := d.mul (part_has i (G.dw_smooth t hh j).differentiableAt_one)
  have hd := (h1.add h2).div (z.mul k) (by
    simp only [Pi.mul_apply,row_self]; exact (G.ab_pos t hh).ne')
  apply via_row i
  apply hd.congr_deriv
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,row_self]
  unfold diff ou' ow' os' os ou ow Aux.A1 Aux.A2 dq dk Q K
  ring

theorem jac :
    r.du false t h*r.dw true t h-r.dw false t h*r.du true t h =
      Chart.m*r.det t*r.ab t h/(2*r.den t h) := by
  change d1 r.U t h*d2 r.W t h-d1 r.W t h*d2 r.U t h = _
  rw [G.U_1 t hh,G.U_2 t hh,G.W_1 t hh,G.W_2 t hh,G.lam_2 t hh]
  unfold det ab
  field_simp [(G.lam_pos t hh).ne',(G.den_pos t hh).ne']
  ring

theorem cur_eq : r.cur t h =
    (r.du false t h*r.dw true t h-r.dw false t h*r.du true t h)*curl (r.U t h) (r.W t h)/(r.ab t h)^2 := by
  rw [G.jac t hh,cur]
  field_simp [(G.ab_pos t hh).ne',(G.den_pos t hh).ne']

theorem exterior : d1 (r.n true) t h-d2 (r.n false) t h = r.cur t h := by
  change part false (r.n true) t h-part true (r.n false) t h = _
  have hu : part true (r.du false) t h = part false (r.du true) t h :=
    parts_swap true false ((G.U_smooth t hh).of_le (by norm_num))
  have hw : part true (r.dw false) t h = part false (r.dw true) t h :=
    parts_swap true false ((G.W_smooth t hh).of_le (by norm_num))
  rw [G.diff_eq t hh,G.diff_eq t hh,hu,hw,diff_sub,G.cur_eq t hh]
  rfl

end Rays.Regular
end
end Whole77
