import Quartic77.Upper.Detect.Critical
import Quartic77.Upper.Detect.WallTrigger

/-! The U-axis crossings have fixed orientation on each side of the peak. -/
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

variable {Γ : Set Plane} (l : ChartLoop Γ) {F : ℝ} {i : Bool}
def rot (P : Plane) := (U P.1 P.2,W P.1 P.2)
theorem rot_inj : Injective rot := by
  intro x y h
  have u : U x.1 x.2=U y.1 y.2 := congrArg Prod.fst h
  have w : W x.1 x.2=W y.1 y.2 := congrArg Prod.snd h
  obtain ⟨ha,hb⟩ := coords x.1 x.2
  rw [u,w] at ha hb
  exact Prod.ext (ha.trans (coords _ _).1.symm) (hb.trans (coords _ _).2.symm)
theorem rot_cont : Continuous rot := by unfold rot U W Fixed.Aux.U Fixed.Aux.W;fun_prop
theorem rot_zero : rot 0=0 := by
  unfold rot U W Fixed.Aux.U Fixed.Aux.W;simp

def frame : Loop where
  z := rot ∘ l.z
  V := rot ∘ l.V
  T := l.T
  pos := l.pos
  repeatZ t := congrArg rot (l.repeatZ t)
  der t := (du l t).prodMk (dw l t)
  cont := rot_cont.comp l.cont
  nonzero t h := l.nonzero t (rot_inj (h.trans rot_zero.symm))
  simple a b u v h := l.simple a b u v (rot_inj h)

variable {l}
theorem sign_prod {u v w : ℝ} (h : 0 < u*v) (h' : 0 < v*w) : 0 < u*w := same_dir h' h

theorem Spot.whalf {x y : ℝ} (h : Spot F x y) (ht : U x y=0) (hi : 0 < sign i*L y) :
    0 < sign i*W x y := by
  have hb := (coords x y).2
  rw [ht,mul_zero,zero_add] at hb
  have hw := h.u_tube (by rw [ht,abs_zero];positivity)
  have hm : 93/100 < c := Chart.rotation_bounds.1
  have hd : d ≤ 284/1000 := Peak77.d_sharp.2.trans (by norm_num)
  have ha := mul_le_mul hm.le hw (by norm_num) (by linarith only [hm])
  change 0 < sign i*(y+d) at hi
  cases i
  · change 0 < -1*W x y
    change 0 < -1*(y+d) at hi
    by_contra! hv
    have hz : 0 ≤ W x y := by linarith
    rw [abs_of_nonneg hz] at ha
    linarith only [ha,hi,hb,Chart.d_bounds.1]
  · change 0 < 1*W x y
    change 0 < 1*(y+d) at hi
    by_contra! hv
    have hz : W x y ≤ 0 := by linarith
    rw [abs_of_nonpos hz] at ha
    linarith only [ha,hi,hb,hd]

theorem Track.forward (h : Track l F) (s : Face l i) {t : ℝ} (ht : 𝒰 l t=0) :
    0 < (sign i*R true-𝒲 l t)*U (l.V t).1 (l.V t).2 := by
  let x := l.x t
  let y := l.y t
  let w := 𝒲 l t
  let z := sign i*R true
  have hu : U x y=0 := ht
  have hh : 0 < sign i*w := (h.point t).whalf ht (s t)
  have hz : 0 < w*(z+w) := by
    have hr : 0 < R true := by linarith only [(rb true).1]
    unfold z;linarith only [mul_pos hh hr,sq_nonneg w]
  have he : z^2=1-Z true := by rw [show z=sign i*R true from rfl,mul_pow,sign_sq,one_mul,r2]
  have hp := (h.point t).u_speed (by rw [show U (l.x t) (l.y t)=0 from ht,abs_zero];positivity) h.peak
  have hv : -gw x y=(2*2790*q/m*(w*(z+w)))*(z-w) := by
    have hf := force_eq true x y
    change m*force true x y=2790*q*(Q x y-Z true)+m*gap true*(U x y)^2 at hf
    rw [hu,zero_pow (by decide),mul_zero,add_zero] at hf
    have hq : Q x y=1-w^2 := by
      change 1-(U x y)^2-w^2=_
      rw [hu];ring
    rw [hq] at hf
    change -(-2*w*force true x y)=_
    field_simp [Chart.m_pos.ne']
    linear_combination w*hf - 2790*q*w*he
  have hp' : 0 < (-gw x y)*(-aw x y) := by rw [neg_mul_neg];exact hp
  rw [hv,mul_assoc] at hp'
  have ha : 0 ≤ 2*2790*q/m*(w*(z+w)) := by
    have hq : 0 < q := by linarith only [Chart.q_bounds.1]
    have hm := Chart.m_pos
    positivity
  rw [(velocities l t).1,←mul_div_assoc]
  exact div_pos (pos_of_mul_pos_right hp' ha) (sq_pos_of_ne_zero (l.off t))

theorem Track.avoiding (h : Track l F) (hu : ∀ t,𝒰 l t ≠ 0) (t : ℝ) :
    1/10^120 ≤ |𝒰 l t| := by
  obtain ⟨u,hv⟩ := minimum l (g:=fun P => |(rot P).1|) (rot_cont.fst.abs)
  apply le_trans _ (hv t)
  change 1/10^120 ≤ |𝒰 l u|
  by_contra! ha
  have hp := (h.point u).u_speed (ha.le.trans (by norm_num)) h.peak
  have hm : IsLocalMin (fun t => (𝒰 l t)^2) u := Eventually.of_forall (fun i => by
    have hi : |𝒰 l u| ≤ |𝒰 l i| := hv i
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2)
  have hw := hm.hasDerivAt_eq_zero ((du l u).pow 2)
  rw [(velocities l u).1] at hw
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (hu u)))
    (div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hp.ne')) (pow_ne_zero _ (l.off u)))) hw

theorem Route.origin (h : Route l F) :
    ∃ l' : ChartLoop Γ,Route l' F ∧ clip < |L (l'.y 0)| ∧ 𝒰 l' 0 ≠ 0 := by
  have hs : ∃ t,clip < |L (l.y t)| ∧ 𝒰 l t ≠ 0 := by
    obtain ⟨t,ht⟩ := h.toTrack.exits
    obtain ⟨i,hi⟩ := face_exists l
    by_contra! he
    have ha := h.toTrack.forward hi (he t ht)
    have hc : Continuous (fun s => |L (l.y s)|) := (l.toLoop.continuous.snd.add continuous_const).abs
    have hz : 𝒰 l =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [continuousAt_const.eventually_lt hc.continuousAt ht] with s hs
      exact he s hs
    exact (right_ne_zero_of_mul ha.ne') ((du l t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hz))
  obtain ⟨t,ht,hv⟩ := hs
  refine ⟨l.shift t,⟨⟨h.periodic,fun v => h.point (v+t)⟩,fun v => h.below (v+t)⟩,?_⟩
  change clip < |L (l.y (0+t))| ∧ 𝒰 l (0+t) ≠ 0
  rw [zero_add];exact ⟨ht,hv⟩
end Detect

end
end Quartic77.Upper
