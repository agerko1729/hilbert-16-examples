import Quartic75.Exterior.PECrestMap
import Quartic75.Exterior.PECrestInt

/-!
# Differentiation at the reference ellipse

Variation of the coordinate z along the panel contributes
an exact derivative in the panel coordinate. Its boundary values
vanish, leaving an ordinary rational integrand.
-/
namespace PeakEarly.Crest
noncomputable section
open Quartic75 Set
set_option autoImplicit false
variable {s : ℝ}

def v := -wallU (epX false)
def exactTerm (s : ℝ) := (1-s^2)*s*G (z A s)*v
def target (s : ℝ) := v*H₂ (z A s)/(z A s)^2

theorem vp : 0 < v := neg_pos.mpr (Ellipse.x_left true)
theorem z_ref (s : ℝ) : z A s = EllipseRef.zu (v*s) := by
  unfold z h Ym Q
  rw [(EllipseRef.epX_Q false).1]
  unfold EllipseRef.zu v
  ring

theorem V_ref (s : ℝ) : V A s = v := by
  have h := ue_mix (s:=1) (by norm_num)
  rw [z_ref,mul_one,Ellipse.ue_zu,abs_of_pos vp,one_mul] at h
  rw [h]
  simp only [V,rad,sub_self,zero_mul,add_zero]

theorem v_sq : v^2 = q/delta*h A := by
  rw [← V_ref 0,V,Real.sq_sqrt (le_trans (by norm_num) (rad_bounds A_band (by norm_num)).1)]
  simp only [rad,sub_self,zero_mul,add_zero]

theorem V_der (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => V x s) ((1+D A s)*v/(2*h A)) A := by
  have hd := (hasDerivAt_id' A).sub_const Ym
  have hr := (hd.add (((hasDerivAt_id' A).sub_const A).mul (D_der A_band hs))).const_mul (q/delta)
  have hn : rad A s ≠ 0 := by linarith only [(rad_bounds A_band (Ioo_subset_Icc_self hs)).1]
  apply (hr.sqrt hn).congr_deriv
  change (q/delta)*(1+(1*D A s+(A-A)*_))/(2*V A s) = _
  rw [V_ref,sub_self,zero_mul,add_zero,show q/delta = v^2/h A from
    (eq_div_iff (h_pos A_band).ne').mpr v_sq.symm]
  field_simp [vp.ne',(h_pos A_band).ne']

theorem G_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 1 G x := by
  unfold G P H₂ Dyadic.ChordForm.H
  fun_prop (disch := positivity)

theorem exact_smooth (hs : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 exactTerm s := by
  have he : ContDiffAt ℝ 1 (fun t => G (z A t)) s :=
    (G_smooth (box_pos (z_mem A_band hs))).comp s (by unfold z; fun_prop)
  unfold exactTerm
  fun_prop

theorem at_ref (hs : s ∈ Ioo (0:ℝ) 1) :
    Cap75.d1 f A s + deriv exactTerm s = target s := by
  have hz := box_pos (z_mem A_band (Ioo_subset_Icc_self hs))
  have hG := (G_smooth hz).differentiableAt_one.hasDerivAt
  have h1 := hG.comp A (z_der A s)
  have h2 := hG.comp s (z_der_s A s)
  have h3 := ((((hasDerivAt_id' A).sub_const Ym).const_mul 2).mul_const (s^2)).mul h1
  have h4 := h3.mul (V_der hs)
  have h5 := (((((hasDerivAt_id' s).pow 2).const_sub 1).mul (hasDerivAt_id' s)).mul h2).mul_const v
  have he : Cap75.d1 f A s =
      (2*s^2*G (z A s) + 2*h A*s^2*(deriv G (z A s)*(1-s^2)))*v +
        2*h A*s^2*G (z A s)*((1+D A s)*v/(2*h A)) := by
    refine h4.deriv.trans ?_
    simp only [Pi.mul_apply,Function.comp_apply,V_ref,mul_one,h]
  have hf : deriv exactTerm s =
      ((1-3*s^2)*G (z A s)+(1-s^2)*s*(deriv G (z A s)*(-2*h A*s)))*v := by
    refine h5.deriv.trans ?_
    simp only [Pi.mul_apply,Function.comp_apply,Pi.pow_apply,Nat.cast_ofNat]
    ring
  rw [he,hf]
  have hid : P (z A s)*E A s = 1 := by
    rw [P,E,← Real.exp_add,show Chart.m*(Real.log (z A s)-Real.log A)+
      Chart.m*(Real.log A-Real.log (z A s)) = 0 by ring,Real.exp_zero]
  calc
    _ = v*(1+s^2*D A s)*G (z A s) := by field_simp [(h_pos A_band).ne']; ring
    _ = v*(P (z A s)*E A s)*H₂ (z A s)/(z A s)^2 := by rw [D_id,G]; ring
    _ = _ := by rw [hid,mul_one]; rfl

#print axioms at_ref
end
end PeakEarly.Crest
