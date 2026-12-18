import Quartic77.Early.Panels
import Quartic77.Early.Body

/- Adapted from Quartic75.Exterior PEPanelEllipseBase, PEPanelRoots, PEPanelEllipsePoint, PEPanelEllipseTail, PEScoreBase, PEPanelEllipseRatio, PEPanelEllipse. -/


/-! # Normalized masses on the two axes of the reference ellipse -/
namespace Early77.Verify.Ell
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m

def ends := Icc (48/1000:ℝ) (80/100)
def line (x s : ℝ) := x+(3*x/4-x)*s
def shape (j : Bool) (z : ℝ) := parts j z (ue z) (we z)
def raw (j : Bool) (z : ℝ) := if j then eU z-eW z else eU z+eW z
def G (j : Bool) (x z : ℝ) := (z/x)^m * shape j z / z^2
def J (j : Bool) (x : ℝ) := ∫ z in L..x, G j x z
def curve (j : Bool) (x : ℝ) : Curve := ⟨if j then .jump else .base, x,3*x/4,1⟩
def f (j : Bool) (x s : ℝ) := x/4*G j x (line x s)

variable {x s z : ℝ}

theorem Yp_mem : Yp ∈ ends := ⟨by linarith only [Yp_bounds.1],by linarith only [Yp_bounds.2]⟩
theorem Z_mem {F : ℝ} (ht : Good F) : Z F ∈ ends :=
  ⟨(ht.small.trans ht.lower).le,ht.zl.le⟩

theorem L_bounds : 1/100 ≤ L ∧ L ≤ 2/100 := Body.L_range

theorem pos (hx : x ∈ ends) : 0 < x := lt_of_lt_of_le (by norm_num) hx.1

theorem cut (hx : x ∈ ends) : L ≤ 3*x/4 ∧ 3*x/4 ≤ x :=
  ⟨by linarith only [L_bounds.2,hx.1],by linarith only [hx.1]⟩

theorem line_mem (hx : x ∈ ends) (hs : s ∈ Icc (0:ℝ) 1) : line x s ∈ Icc (3*x/4) x := by
  unfold line
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs.2 (pos hx).le]
  · linarith only [mul_nonneg (pos hx).le hs.1]

theorem raw_cont (j : Bool) : Continuous (raw j) := by
  cases j
  · exact eU_cont.add eW_cont
  · exact eU_cont.sub eW_cont

theorem raw_eq (j : Bool) (hx : 0 < x) (hz : 0 < z) :
    G j x z = (x^m)⁻¹ * raw j z := by
  unfold G shape raw parts eU eW
  rw [Real.div_rpow hz.le hx.le,Real.rpow_sub hz,Real.rpow_two]
  cases j <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

theorem G_cont (j : Bool) (hx : 0 < x) (hz : 0 < z) : ContinuousAt (G j x) z := by
  have h : Continuous (fun z => (x^m)⁻¹*raw j z) := continuous_const.mul (raw_cont j)
  exact h.continuousAt.congr_of_eventuallyEq ((lt_mem_nhds hz).mono (fun _ hh => raw_eq j hx hh))

theorem J_eq (j : Bool) (hx : x ∈ ends) :
    J j x = (x^m)⁻¹ * (∫ z in L..x, raw j z) := by
  rw [J,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le ((cut hx).1.trans (cut hx).2)] at hz
  exact raw_eq j (pos hx) (EllipseRef77.L_pos.trans_le hz.1)

theorem H_bounds (hz : z ∈ Icc (0:ℝ) 1) : |H₁ z| ≤ 54000 ∧ |H₂ z| ≤ 54000 := by
  have hv : |z| ≤ 1 := by rw [abs_of_nonneg hz.1]; exact hz.2
  exact ⟨H_size a0_size a1_size a2_size hv,H_size a3_size a4_size a5_size hv⟩

theorem root_upper (hz : z ∈ Icc (0:ℝ) 1) : |ue z| ≤ 2 ∧ |we z| ≤ 2 := by
  have hu := mul_nonneg Peak77.Coords.q_pos.le hz.1
  have hw := mul_le_mul_of_nonneg_left hz.2 Peak77.Coords.p_pos.le
  unfold ue we
  constructor <;> rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff] <;>
    refine ⟨by norm_num,(div_le_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr ?_⟩ <;>
    linarith only [hu,hw,Peak77.q_bounds.2,PK77.delta_range.1]

theorem shape_bound (j : Bool) (hz : z ∈ Icc (0:ℝ) 1) : |shape j z| ≤ 10^6 := by
  have h1 := prod (H_bounds hz).2 (root_upper hz).1
  have h2 := prod (H_bounds hz).1 (root_upper hz).2
  cases j
  · exact (plus h1 h2).trans (by norm_num)
  · exact (minus h1 h2).trans (by norm_num)

theorem G_bound (j : Bool) (hx : x ∈ ends) (hz : z ∈ Icc L x) :
    |G j x z| ≤ 10^10*(z/x)^m := by
  have hp := EllipseRef77.L_pos.trans_le hz.1
  have hr := Real.rpow_pos_of_pos (div_pos hp (pos hx)) m
  have hh : 1/10000 ≤ z^2 := by nlinarith only [L_bounds.1,hz.1]
  have hg := shape_bound j ⟨hp.le,by linarith only [hz.2,hx.2]⟩
  rw [G,abs_div,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg z),div_le_iff₀ (sq_pos_of_pos hp)]
  linarith only [mul_le_mul_of_nonneg_left hg hr.le,mul_le_mul_of_nonneg_left hh hr.le]

end
end Early77.Verify.Ell

/-! # Stability of the positive square roots on the axis panels -/
namespace Early77.Verify
noncomputable section
open Quartic77.Fixed Set
set_option autoImplicit false

theorem axis_lower {z : ℝ} (hz : 35/1000 ≤ z) (hu : z ≤ 9046/10000) :
    1/1000 ≤ ue z ∧ 1/1000 ≤ we z := by
  have hq := mul_le_mul_of_nonneg_left hu Peak77.Coords.q_pos.le
  have hp := mul_le_mul_of_nonneg_left hz Peak77.Coords.p_pos.le
  unfold ue we
  constructor <;> apply Real.le_sqrt_of_sq_le <;>
    apply (le_div_iff₀ Quartic77.Fixed.Dyadic.ChordForm.delta_pos).mpr <;>
    linarith only [hp,hq,Peak77.p_bounds.2,Peak77.q_bounds.1,PK77.delta_range.2]

theorem root_error {a v tol : ℝ} (ha : 0 ≤ a) (hv : 1/1000 ≤ Real.sqrt (v/delta))
    (he : |delta*a^2-v| ≤ tol) : |a-Real.sqrt (v/delta)| ≤ 1000*tol := by
  let b := Real.sqrt (v/delta)
  have hh : 0 < b := lt_of_lt_of_le (by norm_num) hv
  have hs : b^2 = v/delta := Real.sq_sqrt (Real.sqrt_pos.mp hh).le
  have hd : 1/1000 ≤ delta*(a+b) := by
    have hu : 1 ≤ delta := by linarith only [PK77.delta_range.1]
    exact le_trans (show 1/1000 ≤ a+b from le_trans hv (le_add_of_nonneg_left ha))
      (le_mul_of_one_le_left (add_nonneg ha hh.le) hu)
  rw [show delta*a^2-v = delta*(a+b)*(a-b) by
    linear_combination (eq_div_iff Quartic77.Fixed.Dyadic.ChordForm.delta_pos.ne').mp hs,
    abs_mul,abs_of_nonneg (show 0 ≤ delta*(a+b) by linarith only [hd])] at he
  change |a-b| ≤ _
  linarith only [he,mul_le_mul_of_nonneg_right hd (abs_nonneg (a-b))]

theorem Roots.errors {z e b : ℝ} (hr : Roots z e b) (hz : 35/1000 ≤ z) (hu : z ≤ 9046/10000) :
    |e-ue z| ≤ 1000*tol ∧ |b-we z| ≤ 1000*tol :=
  ⟨root_error hr.ep (axis_lower hz hu).1 hr.eu,root_error hr.bp (axis_lower hz hu).2 hr.ew⟩

end
end Early77.Verify

/-! # Error control for the ellipse panel density -/
namespace Early77.Verify.Ell
noncomputable section
open Quartic77.Fixed Set Late77.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m
variable {x z s : ℝ}

theorem ordered (j : Bool) (hx : x ∈ ends) : (curve j x).validRange := by
  have h : 1/40 ≤ 3*x/4 ∧ 3*x/4 ≤ x := ⟨by linarith only [hx.1], (cut hx).2⟩
  cases j <;> exact h

theorem phase (j : Bool) (hx : 0 < x) (hz : 0 < line x s) :
    (curve j x).phase s = (line x s/x)^m := by
  have he : 1*(line x 0/line x s)^(-m) = (line x s/x)^m := by
    rw [one_mul,show line x 0 = x by simp [line],Real.rpow_neg (div_nonneg hx.le hz.le),
      Real.div_rpow hx.le hz.le,inv_div,Real.div_rpow hz.le hx.le]
  cases j <;> exact he

private theorem parts_err (j : Bool) {e b : ℝ} (hr : Roots z e b) (hl : 35/1000 ≤ z) (hu : z ≤ 80/100) :
    |parts j z e b-shape j z| ≤ 2*10^8*tol := by
  have hh := H_bounds (z := z) ⟨by linarith only [hl],by linarith only [hu]⟩
  have he := hr.errors hl (by linarith only [hu])
  have h1 := prod hh.2 he.1
  have h2 := prod hh.1 he.2
  cases j
  · rw [show parts false z e b-shape false z = H₂ z*(e-ue z)+H₁ z*(b-we z) by
      simp only [parts,shape,Bool.false_eq_true,if_false]; ring]
    exact (plus h1 h2).trans (by norm_num [tol])
  · rw [show parts true z e b-shape true z = H₂ z*(e-ue z)-H₁ z*(b-we z) by
      simp only [parts,shape,if_true]; ring]
    exact (minus h1 h2).trans (by norm_num [tol])

private theorem weighted (j : Bool) {t e b : ℝ} (hx : x ∈ ends) (hz : z ∈ Icc (3*x/4) x)
    (ht : |t-(z/x)^m| ≤ tol) (hr : Roots z e b) :
    |t*parts j z e b-(z/x)^m*shape j z| ≤ 10^10*tol := by
  have hl : 35/1000 ≤ z := by linarith only [hx.1,hz.1]
  have hu := hz.2.trans hx.2
  have hp := div_nonneg (show 0 ≤ z by linarith only [hl]) (pos hx).le
  have hb := Real.rpow_le_one hp ((div_le_one (pos hx)).mpr hz.2) Chart.m_pos.le
  have hj : |t| ≤ 2 := abs_le.mpr ⟨by
      linarith only [(abs_le.mp ht).1,Real.rpow_nonneg hp m,show tol ≤ 1 by norm_num [tol]],
    by linarith only [(abs_le.mp ht).2,hb,show tol ≤ 1 by norm_num [tol]]⟩
  have h1 := prod hj (parts_err j hr hl hu)
  have h2 := prod ht (shape_bound j (z:=z) ⟨by linarith only [hl],by linarith only [hu]⟩)
  rw [show t*parts j z e b-(z/x)^m*shape j z =
    t*(parts j z e b-shape j z)+(t-(z/x)^m)*shape j z by ring]
  exact (plus h1 h2).trans (by norm_num [tol])

theorem point (j : Bool) (hx : x ∈ ends) : Estimate (curve j x) (f j x) (1/10^80) := by
  intro s hs d hd t v ht hr
  let z := line x s
  have hz : z ∈ Icc (3*x/4) x := line_mem hx hs
  have hp : 0 < z := by linarith only [hz.1,hx.1]
  have hs2 : 1/1000 ≤ z^2 := by nlinarith only [show 35/1000 ≤ z by linarith only [hz.1,hx.1]]
  rw [phase j (pos hx) hp] at ht
  obtain ⟨e,b,he⟩ : ∃ e b, Ellipse j z (d*(3*x/4-x)) t e b v := by cases j <;> exact hr
  have hw := weighted j hx hz ht he.roots
  have dx : |d*(x/4)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hd.1 (show 0 ≤ x/4 by linarith only [hx.1]))]
    linarith only [mul_le_mul_of_nonneg_right hd.2 (pos hx).le,hx.2]
  have hg : z^2*f j x s = x/4*((z/x)^m*shape j z) := by
    change z^2*(x/4*((z/x)^m*shape j z/z^2)) = _
    field_simp
  have hb : |z^2*(v-d*f j x s)| ≤ tol+1*(10^10*tol) := by
    rw [show z^2*(v-d*f j x s) = (z^2*v+d*(3*x/4-x)*t*parts j z e b)+
      d*(x/4)*(t*parts j z e b-(z/x)^m*shape j z) by linear_combination -d*hg]
    exact plus he.res (prod dx hw)
  rw [abs_mul,abs_of_nonneg (sq_nonneg z)] at hb
  have hb' := (mul_le_mul_of_nonneg_right hs2 (abs_nonneg (v-d*f j x s))).trans hb
  unfold tol at hb'
  linarith only [hb']

end
end Early77.Verify.Ell

/-! # Truncating the portion below three quarters of the endpoint -/
namespace Early77.Verify.Ell
noncomputable section
open Quartic77.Fixed Set MeasureTheory
set_option autoImplicit false
set_option exponentiation.threshold 1024
local notation "m" => Chart.m
variable {x y z : ℝ}

theorem decay (hz : 0 ≤ z) (hu : z ≤ 3/4) : z^m ≤ 1/10^80 := calc
  _ ≤ (3/4:ℝ)^m := Real.rpow_le_rpow hz hu Chart.m_pos.le
  _ ≤ (3/4:ℝ)^(700:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by linarith only [Chart.m_bounds.1])
  _ ≤ _ := by norm_num

theorem J_size (j : Bool) (hx : x ∈ ends) : |J j x| ≤ 10^10 := by
  have hm := (cut hx).1.trans (cut hx).2
  have hb : ∀ z ∈ uIoc L x, ‖G j x z‖ ≤ 10^10 := by
    intro z hz
    have he : z ∈ Icc L x := uIcc_of_le hm ▸ uIoc_subset_uIcc hz
    have hp : (z/x)^m ≤ 1 := Real.rpow_le_one (div_nonneg (EllipseRef77.L_pos.le.trans he.1) (pos hx).le)
      ((div_le_one (pos hx)).mpr he.2) Chart.m_pos.le
    exact (G_bound j hx he).trans (by linarith only [hp])
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm)] at hi
  exact hi.trans (by linarith only [EllipseRef77.L_pos,hx.2])

private theorem tail (j : Bool) (hx : x ∈ ends) :
    |∫ z in L..3*x/4, G j x z| ≤ 1/10^70 := by
  have hb : ∀ z ∈ uIoc L (3*x/4), ‖G j x z‖ ≤ 1/10^70 := by
    intro z hz
    have he : z ∈ Icc L (3*x/4) := uIcc_of_le (cut hx).1 ▸ uIoc_subset_uIcc hz
    have hd : z/x ≤ 3/4 := (div_le_iff₀ (pos hx)).mpr (by linarith only [he.2])
    have hp := decay (div_nonneg (EllipseRef77.L_pos.le.trans he.1) (pos hx).le) hd
    exact (G_bound j hx ⟨he.1,he.2.trans (cut hx).2⟩).trans (by linarith only [hp])
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut hx).1)] at hi
  exact hi.trans (by linarith only [EllipseRef77.L_pos,hx.2])

theorem f_cont (j : Bool) (hx : x ∈ ends) : ContinuousOn (f j x) (Icc (0:ℝ) 1) := by
  intro s hs
  have hp := EllipseRef77.L_pos.trans_le ((cut hx).1.trans (line_mem hx hs).1)
  have hd := (G_cont j (pos hx) hp).comp (show ContinuousAt (line x) s by unfold line; fun_prop)
  exact (hd.const_mul _).continuousWithinAt

theorem truncated (j : Bool) (hx : x ∈ ends) :
    |(∫ s in (0:ℝ)..1, f j x s)-J j x| ≤ 1/10^70 := by
  have hi {y z : ℝ} (hy : 0 < y) (hz : 0 < z) : IntervalIntegrable (G j x) volume y z :=
    ContinuousOn.intervalIntegrable fun _ hu =>
      (G_cont j (pos hx) ((lt_min hy hz).trans_le hu.1)).continuousWithinAt
  have hm := EllipseRef77.L_pos.trans_le (cut hx).1
  have he : (∫ s in (0:ℝ)..1, f j x s) = ∫ z in 3*x/4..x, G j x z := by
    have hu := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) (G j x) (3*x/4-x) x
    simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at hu
    rw [show x+(3*x/4-x)=3*x/4 by ring] at hu
    unfold f line
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_symm x (3*x/4)]
    linarith only [hu]
  rw [he,J,← intervalIntegral.integral_add_adjacent_intervals (hi EllipseRef77.L_pos hm) (hi hm (pos hx)),
    sub_add_eq_sub_sub_swap,sub_self,zero_sub,abs_neg]
  exact tail j hx

end
end Early77.Verify.Ell

namespace Early77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Verify

def Ratio (F R : ℝ) : Prop :=
  (Z F ≤ Yp ∧ ∃ jf v, Sum (ratioC F) jf v ∧ 1/10^10 ≤ jf ∧ R = jf⁻¹) ∨
  (Yp ≤ Z F/4 ∧ R = 0)

def score (F R j u b p t c : ℝ) :=
  (B (epX true)+j)*R/(-K (l F)) + u - b/(-K (l F)) + p +
    (c + B (l F)/K (l F) - Low77.Fractions.sl - (Data.g:ℝ)/Ym) + t

end Verify

end
end Early77

/-! # Stable recovery of the ellipse power ratio -/
namespace Early77.Verify.Ell
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
local notation "m" => Chart.m

private theorem reciprocal {x y : ℝ} (hx : 1/10^10 ≤ x) (he : |x-y| ≤ tol) :
    |x⁻¹| ≤ 10^10 ∧ |x⁻¹-y⁻¹| ≤ 1/10^80 := by
  have hy : 1/10^11 ≤ y := by
    unfold tol at he
    linarith only [hx,(abs_le.mp he).2]
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have yp : 0 < y := lt_of_lt_of_le (by norm_num) hy
  constructor
  · rw [abs_of_pos (inv_pos.mpr xp),←one_div,div_le_iff₀ xp]
    linarith only [hx]
  · have ha : 1/10^21 ≤ x*y := by
      linarith only [mul_le_mul hx hy (by norm_num) xp.le]
    rw [show x⁻¹-y⁻¹ = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos xp yp),
      abs_sub_comm y,div_le_iff₀ (mul_pos xp yp)]
    unfold tol at he
    linarith only [ha,he]

theorem ratio_error {F R : ℝ} (h : Good F) (hr : Ratio F R) :
    |R| ≤ 10^10 ∧ |R-(Yp/Z F)^m| ≤ 1/10^80 := by
  have hp := div_pos (pos Yp_mem) h.Zp
  rcases hr with ⟨hz,jf,v,p,hj,rfl⟩ | ⟨hz,rfl⟩
  · have ho : (ratioC F).validRange := ⟨show 1/40 ≤ Z F by linarith only [(Z_mem h).1],hz⟩
    have hm := p.marker ho
    have he : (ratioC F).phase 1 = ((Yp/Z F)^m)⁻¹ := by
      change 1*((Yp+(Z F-Yp)*0)/(Yp+(Z F-Yp)*1))^(-m) = _
      rw [one_mul,mul_zero,add_zero,mul_one,show Yp+(Z F-Yp)=Z F by ring,Real.rpow_neg hp.le]
    rw [he] at hm
    simpa only [inv_inv] using reciprocal hj hm
  · refine ⟨by norm_num,?_⟩
    rw [zero_sub,abs_neg,abs_of_pos (Real.rpow_pos_of_pos hp m)]
    exact decay hp.le ((div_le_iff₀ h.Zp).mpr (by linarith only [hz,h.Zp]))

end
end Early77.Verify.Ell

/-! # From polynomial residuals to the two normalized ellipse terms -/
namespace Early77.Verify
noncomputable section
open Quartic77.Fixed Late77.ArcSize
set_option autoImplicit false
local notation "m" => Chart.m
variable {x F : ℝ}

namespace Ell

theorem mass (j : Bool) (hx : x ∈ ends) {jf v : ℝ} (p : Sum (curve j x) jf v) :
    |v-J j x| ≤ 1/10^69 := by
  have he := p.error (ordered j hx) (f_cont j hx) (point j hx) (by norm_num)
  exact (abs_sub_le v (∫ s in (0:ℝ)..1, f j x s) (J j x)).trans
    (by linarith only [he,truncated j hx])

theorem weight_at (h : Good F) : weight F = (Z F)^m*(-K (l F)) := by
  rw [←weight_eq F h.Zp,h.kAt_Z]

theorem k_one (h : Good F) : 1/2 ≤ -K (l F) := (Locate.kl ⟨h.left.1.le,h.left.2.le⟩).1.le

theorem base_eq (h : Good F) : base F = J false (Z F)/(-K (l F)) := by
  rw [base,weight_at h,J_eq false (Z_mem h)]
  simp only [raw,Bool.false_eq_true,if_false,div_eq_mul_inv,mul_inv_rev]
  ring

theorem jump_eq (h : Good F) :
    jump F = (B (epX true)+J true Yp)*(Yp/Z F)^m/(-K (l F)) := by
  have hy := Real.rpow_pos_of_pos (pos Yp_mem) m
  have hz := Real.rpow_pos_of_pos h.Zp m
  have hk : K (l F) ≠ 0 := by linarith only [k_one h]
  rw [jump,Sp,weight_at h,Real.div_rpow (pos Yp_mem).le h.Zp.le,J_eq true Yp_mem]
  simp only [raw,if_true]
  rw [intervalIntegral.integral_sub (eU_cont.intervalIntegrable L Yp) (eW_cont.intervalIntegrable L Yp),
    show eu (epX true) = Yp^m * B (epX true) from rfl]
  field_simp
  ring

end Ell

private theorem div_error (h : Good F) {a b : ℝ} (he : |a-b| ≤ 1/10^50) :
    |a/(-K (l F))-b/(-K (l F))| ≤ 1/10^49 := by
  have hk : 0 < -K (l F) := lt_of_lt_of_le (by norm_num) (Ell.k_one h)
  rw [←sub_div,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  linarith only [he,Ell.k_one h]

theorem base_error {jf v : ℝ} (h : Good F) (p : Sum (baseC F) jf v) :
    |v/(-K (l F))-base F| ≤ 1/10^49 := by
  rw [Ell.base_eq h]
  exact div_error h ((Ell.mass false (Ell.Z_mem h) p).trans (by norm_num))

theorem jump_error {R jf j : ℝ} (h : Good F) (hr : Ratio F R) (p : Sum jumpC jf j) :
    |(B (epX true)+j)*R/(-K (l F))-jump F| ≤ 1/10^49 := by
  rw [Ell.jump_eq h]
  apply div_error h
  have hv := Ell.ratio_error h hr
  have h1 := prod (Ell.mass true Ell.Yp_mem p) hv.1
  have h2 := prod (plus Body.B_right (Ell.J_size true Ell.Yp_mem)) hv.2
  rw [show (B (epX true)+j)*R-(B (epX true)+Ell.J true Yp)*(Yp/Z F)^m =
    (j-Ell.J true Yp)*R+(B (epX true)+Ell.J true Yp)*(R-(Yp/Z F)^m) by ring]
  exact (plus h1 h2).trans (by norm_num)


end
end Early77.Verify
