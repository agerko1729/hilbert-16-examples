import Quartic77.Upper.Exterior.SlopeCurve

/-!
# A residual that stays regular at both turns

The derivative of the undivided residual contains a factor σ.
Starting at the turn, the mean value bound gains a second factor
of σ. The estimate for the divided residual is uniform to the axis.
-/
namespace Lower77.Flow
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {F x y z v ε : ℝ} {i : Bool}
local notation "m" => Chart.m

theorem sq_error (h : |delta*(x^2-y^2)| ≤ ε) (hp : 1/128 ≤ x) (hy : 0 ≤ y) :
    |x-y| ≤ 16*ε := by
  have hd : 0 < delta := by linarith only [delta_big]
  have hv : 1/16 ≤ delta*(x+y) := by
    have hm := mul_le_mul delta_big.le (show 1/128 ≤ x+y by linarith) (by norm_num) hd.le
    linarith only [hm]
  rw [show delta*(x^2-y^2)=delta*(x+y)*(x-y) by ring,abs_mul,
    abs_of_nonneg (by linarith only [hv] : 0 ≤ delta*(x+y))] at h
  linarith only [h,mul_le_mul_of_nonneg_right hv (abs_nonneg (x-y))]

def U (F : ℝ) (i : Bool) (v : ℝ) := Arc.U ((frame F).turn i) ((frame F).limit i) (sigma v)
def res (d z k s w w' : ℝ) := delta*z*w*(2*s*w'-w)+d*(m*k-q*z)

variable {w : ℝ → ℝ}
local notation "Zc" => Frame.curve (frame F) i
local notation "D₀" => Frame.dist (frame F) i

def defect (F : ℝ) (i : Bool) (w : ℝ → ℝ) (v : ℝ) :=
  delta*(sigma v*w v)^2-T F ((frame F).curve i v)

theorem defect_der (hp : 0 < Zc v) (hd : DifferentiableAt ℝ w v) :
    HasDerivAt (defect F i w)
      (sigma v*res D₀ (Zc v) (kAt F (Zc v)) (sigma v) (w v) (deriv w v) / Zc v) v := by
  have hr := (((sigma_der v).mul hd.hasDerivAt).pow 2).const_mul delta
  apply (hr.sub ((T_der F hp).comp v ((frame F).curve_der i v))).congr_deriv
  unfold res
  norm_num only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.mul_apply]
  field_simp
  ring

theorem U_pos (ht : Good F) (hv : v ∈ unit) : 0 < U F i v :=
  Real.sqrt_pos.mpr (Arc.R_pos ht i (mark_mem ht i) (sigma_mem hv))

theorem defect_eq (ht : Good F) (hv : v ∈ unit) :
    defect F i w v = (sigma v)^2*(delta*(w v^2-(U F i v)^2)) := by
  have hp := Arc.endpt_pos ht i
  have he := Arc.endpt_eq ht i
  have hq := Arc.Z_pos ht i (mark_mem ht i) (sigma_mem hv)
  have hr := Arc.R_pos ht i (mark_mem ht i) (sigma_mem hv)
  have hh := Arc.rad_eq hp he hq
  change T F (Zc v)/delta = sigma v^2*Arc.R _ _ _ at hh
  have hj : (U F i v)^2 = Arc.R (Arc.endpt i F) ((frame F).limit i) (sigma v) :=
    Real.sq_sqrt hr.le
  rw [defect,hj,(div_eq_iff (by linarith only [delta_big] : delta ≠ 0)).mp hh]
  ring

theorem defect_axis (ht : Good F) :
    res D₀ (Zc 1) (kAt F (Zc 1)) (sigma 1) (w 1) (deriv w 1) =
    -(Zc 1)*(delta*((w 1)^2-(U F i 1)^2)) := by
  have hp := Arc.endpt_pos ht i
  have hr := Arc.R_pos ht i (mark_mem ht i) (sigma_mem ⟨by norm_num,le_rfl⟩)
  have hu : (U F i 1)^2 = Arc.R (Arc.endpt i F) ((frame F).limit i) (sigma 1) := Real.sq_sqrt hr.le
  rw [hu,show sigma 1=0 by norm_num [sigma],Frame.endR,turn_eq,Arc.R_zero hp,←Arc.endpt_eq ht i]
  unfold res Frame.dist PK77.Move.det
  rw [turn_eq]
  field_simp [hp.ne',(by linarith only [delta_big] : delta ≠ 0)]
  ring

theorem root_bound {M : ℝ} (ht : Good F) (hM : 0 < M) (ha : 1 ≤ M*a F)
    (hd : ∀ v ∈ unit, DifferentiableAt ℝ w v)
    (hs : ∀ v ∈ unit, |res D₀ (Zc v) (kAt F (Zc v)) (sigma v) (w v) (deriv w v)| ≤ ε)
    (hv : v ∈ unit) (hw : 1/128 ≤ w v) : |w v-U F i v| ≤ 32*M*ε := by
  have zl {s : ℝ} (h : s ∈ unit) := ha.trans (mul_le_mul_of_nonneg_left (curve_low ht i h) hM.le)
  have zp {s : ℝ} (h : s ∈ unit) : 0 < Zc s := ht.turns.pos.trans_le (curve_low ht i h)
  have he := (abs_nonneg _).trans (hs v hv)
  have hd' {s : ℝ} (h : s ∈ unit) := defect_der (zp h) (hd _ h)
  have hm : |delta*((w v)^2-(U F i v)^2)| ≤ 2*M*ε := by
    rcases hv.2.eq_or_lt with rfl|hl
    · have hj := hs 1 hv
      rw [defect_axis ht,abs_mul,abs_neg,abs_of_pos (zp hv)] at hj
      linarith only [mul_le_mul_of_nonneg_left hj hM.le,mul_nonneg hM.le he,mul_le_mul_of_nonneg_right (zl hv)
          (abs_nonneg (delta*((w 1)^2-(U F i 1)^2)))]
    have hb : 0 < sigma v := by unfold sigma; linarith only [hl]
    have hc : Icc v 1 ⊆ unit := Icc_subset_Icc_left hv.1
    have hk := slope hv.2 (fun _ h => (hd' (hc h)).differentiableAt)
      (ε:=M*sigma v*ε) (fun s h => by
        have h' := hc (Ioo_subset_Icc_self h)
        rw [(hd' h').deriv,abs_div,abs_mul,abs_of_nonneg (sigma_mem h').1,abs_of_pos (zp h'),
          div_le_iff₀ (zp h')]
        have h₁ : sigma s ≤ sigma v := by unfold sigma; linarith only [h.1]
        have h₂ := mul_le_mul h₁ (hs s h') (abs_nonneg _) hb.le
        linarith only [h₂,mul_le_mul_of_nonneg_left (zl h') (mul_nonneg hb.le he)])
    have h₀ : defect F i w 1 = 0 := by rw [defect_eq ht ⟨by norm_num,le_rfl⟩]; norm_num [sigma]
    rw [h₀,zero_sub,abs_neg,defect_eq ht hv,abs_mul,abs_of_nonneg (sq_nonneg _),
      show 1-v=2*sigma v by unfold sigma; ring] at hk
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb)
    linarith only [hk]
  linarith only [sq_error hm hw (U_pos ht hv).le,he]

end
end Lower77.Flow
