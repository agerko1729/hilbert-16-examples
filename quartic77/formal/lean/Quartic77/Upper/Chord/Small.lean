import Quartic77.Upper.Chord.Width

/-! # A quadratic lower bound all the way to the degenerate chord -/
namespace Quartic77.Chord.Exact
open Fixed Fixed.Dyadic Center77.Nominal Set
open Tangency.IntPoly (eval)
noncomputable section
set_option exponentiation.threshold 512
variable {x h : ℝ}

def firstHeight : ℝ := (1/(40*10^16))^2
def coeff : ℤ := Proposal.row0.tail.headD 0
def rest := Proposal.row0.tail.tail
def grad (x : ℝ) := (10^8/10^380) * ((coeff:ℝ)+u x * eval rest (u x))

theorem wall_grad (x : ℝ) : P x wall = (x-ξ)*grad x := by
  rw [P,v_wall,on_wall,Mval,show first Proposal.primitive = 0::coeff::rest from rfl,
    eval,eval,Int.cast_zero,zero_add]
  unfold grad
  rw [show u x = 10^8*(x-ξ) from rfl]
  ring

theorem grad_negative (hw : (x-ξ)^2 ≤ firstHeight) : grad x ≤ -1/10^305 := by
  have hu : |u x| ≤ 1/((4000000000:ℤ):ℝ) := by
    unfold firstHeight at hw
    rw [abs_le]
    push_cast
    rw [show u x = 10^8*(x-ξ) from rfl]
    constructor <;> nlinarith only [hw]
  have hc : coeff + Row.weight 4000000000 (0::rest) ≤ -(10^67:ℤ) := by decide +kernel
  have hs : (coeff:ℝ)+(Row.weight 4000000000 (0::rest):ℝ) ≤ -(10^67:ℝ) := by exact_mod_cast hc
  have hp := (abs_le.mp (Row.weight_bound (0::rest) 4000000000 (by norm_num) hu)).2
  rw [eval, Int.cast_zero, zero_add] at hp
  unfold grad
  linarith only [hs,hp]

theorem first_band (hp : 0 < h) (hh : h ≤ firstHeight) : h ∈ band true :=
  ⟨hp,hh.trans_lt (by norm_num [firstHeight,rad])⟩

theorem first_der (hp : 0 < h) (hh : h ≤ firstHeight) : 2*h/10^310 ≤ deriv test h := by
  have hb := first_band hp hh
  have hc := (endpoints hb).contacts
  have hl := grad_negative ((parabolic hc.apos.1 hc.apos.2 hc.left).trans hh)
  have hr := grad_negative ((parabolic hc.bpos.1 hc.bpos.2 hc.right).trans hh)
  have ht := (abs_le.mp (slope_width hb)).1
  rw [wall_grad,wall_grad,err,if_pos rfl] at ht
  have h₁ := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hc.a_lt.le)
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hc.b_gt.le)
  linarith only [ht,h₁,h₂,hp,width_floor hb]

theorem first_value (hp : 0 < h) (hh : h ≤ firstHeight) : h^2/10^310 ≤ test h := by
  let f := fun x => test0 x-x^2/10^310
  have hd (x : ℝ) (hx : x ∈ Ioc 0 h) : HasDerivAt f (deriv test x-2*x/10^310) x := by
    apply ((deriv_pos (first_band hx.1 (hx.2.trans hh))).sub
      (((hasDerivAt_id' x).pow 2).div_const (10^310))).congr_deriv
    ring
  have hc : ContinuousOn f (Icc 0 h) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h₁|h₁
    · subst x
      exact (continuous_zero.sub (by fun_prop)).continuousWithinAt
    · exact (hd x ⟨h₁,hx.2⟩).continuousAt.continuousWithinAt
  have hi (x : ℝ) (hx : x ∈ interior (Icc 0 h)) : x ∈ Ioc 0 h := by
    rw [interior_Icc] at hx
    exact ⟨hx.1,hx.2.le⟩
  have hm : MonotoneOn f (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      (fun x hx => (hd x (hi x hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hv := hi x hx
    rw [(hd x hv).deriv]
    exact sub_nonneg.mpr (first_der hv.1 (hv.2.trans hh))
  have hw := hm ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp.le
  dsimp only [f] at hw
  rw [at_zero,test_pos hp,zero_pow (by decide),zero_div,sub_self] at hw
  exact sub_nonneg.mp hw

theorem early_sign (hp : 1/10^4000 ≤ h) (hh : h ≤ firstHeight) : 1/10^8310 ≤ test h := by
  have hx : 0 < (1/10^4000:ℝ) := by positivity
  refine le_trans ?_ (first_value (hx.trans_le hp) hh)
  rw [show (8310:ℕ) = 4000*2+310 from rfl,pow_add,pow_mul,←div_div,←one_div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hp 2) (by positivity)

theorem tiny_sign (hp : 1/10^4000 ≤ h) (hh : h ≤ 2/10^37) : 1/10^8310 ≤ test h :=
  early_sign hp (hh.trans (by norm_num [firstHeight]))

end
end Quartic77.Chord.Exact
