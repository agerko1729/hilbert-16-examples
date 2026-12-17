import Quartic77.Exterior.RingOuterEnd
import Quartic77.Macro.Density

/- Adapted from Quartic75.Exterior.ARMean, ARRatio, AROuter and ARMassBase. -/

/-!
# The inner branch of the annular contour

The reference density works on both sides of the ellipse. On the
outside the mean-value factor exceeds one. Bernoulli's inequality
for the reciprocal bounds this small amplification.
-/
namespace Ring77
noncomputable section
open Quartic77.Fixed Set
open Low77 (B_eq C_pos P_der P_cont powers₂)
open Low77.Mid (density density_size density_dist)
set_option autoImplicit false
local notation "m" => Chart.m
variable {i : Bool} {F s : ℝ}

namespace Mean
local notation "z" => Z true i F s
local notation "v" => B i s
local notation "kk" => k true i F s

theorem gap (h : Root true i F s z) : v-z = kk/C i := by
  rw [B_eq,← h.eqn]
  unfold k
  field_simp [(C_pos i).ne']
  ring

theorem bounds (h : Root true i F s z) (hk : kk < 1/10^30) :
    z < v ∧ v-z ≤ 1/10^30 := by
  have hp : 0 < kk := kAt_pos _ _
  have he := gap h
  have hu := div_le_self hp.le (C_bounds i).1
  exact ⟨sub_pos.mp (he.symm ▸ div_pos hp (C_pos i)),he.trans_le (hu.trans hk.le)⟩

theorem D_mean (h : Root true i F s z) (hk : kk < 1/10^30) :
    ∃ y ∈ Ioo z v, D i F s = (y/z)^m * density i y := by
  have hp : 0 < kk := kAt_pos _ _
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (P i)
    (fun x => x^(m-2:ℝ)*H i x) (bounds h hk).1
    (P_cont i).continuousOn (fun _ hw => P_der i (h.pos.trans hw.1))
  refine ⟨y,hy,?_⟩
  have hy₀ := h.pos.trans hy.1
  rw [eq_div_iff (sub_pos.mpr (bounds h hk).1).ne',gap h] at he
  have hw : z^m*kk=weight F := power _ h.pos
  rw [D,← he,← hw,Real.div_rpow hy₀.le h.pos.le,density,powers₂ hy₀]
  field_simp [hy₀.ne',(C_pos i).ne',hp.ne',(Real.rpow_pos_of_pos h.pos Chart.m).ne']

private theorem factor {x y : ℝ} (hx : 1/100 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ 1/10^30) :
    |(y/x)^m-1| ≤ 1/10^16 := by
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have yp := xp.trans_le hxy
  have h₁ : 1 ≤ (y/x)^m := Real.one_le_rpow ((one_le_div xp).mpr hxy) Chart.m_pos.le
  have hv : 1-1/10^25 ≤ x/y := (le_div_iff₀ yp).mpr (by linarith only [hx,hxy,hy])
  have he := one_add_mul_self_le_rpow_one_add (s:=-(1/10^25:ℝ)) (by norm_num)
    (show 1 ≤ m by linarith only [Chart.m_bounds.1])
  rw [← sub_eq_add_neg] at he
  have hb := Real.rpow_le_rpow (by norm_num) hv Chart.m_pos.le
  have ht : 1-1/10^20 ≤ (x/y)^m := by linarith only [he,hb,Chart.m_bounds.2]
  have hi : (y/x)^m = ((x/y)^m)⁻¹ := by rw [← Real.inv_rpow (div_pos xp yp).le,inv_div]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),hi]
  have hu := one_div_le_one_div_of_le (by norm_num) ht
  rw [one_div] at hu
  linarith only [hu]

private theorem approx {x y f : ℝ} (hx : 1/100 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ 1/10^30)
    (hf : |f-1| ≤ 1/10^16) : |f*density i x-density i y| ≤ 1/10000 := by
  have h := Cap77.Geom.prod hf (density_size i hx)
  have k := density_dist i (hx.trans hxy) hx
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm] at k
  rw [show (f-1)*density i x=f*density i x-density i x by ring] at h
  linarith only [h,k,hy,abs_sub_le (f*density i x) (density i x) (density i y)]

theorem D_close (h : Root true i F s z) (hk : kk < 1/10^30) (hz : 1/100 ≤ z) :
    |D i F s-density i v| ≤ 1/10000 := by
  obtain ⟨y,hy,he⟩ := D_mean h hk
  rw [he]
  have hd := (bounds h hk).2
  exact approx (hz.trans hy.1.le) hy.2.le (by linarith only [hd,hy.1])
    (factor hz hy.1.le (by linarith only [hd,hy.2]))

theorem A_close (h : Root true i F s z) (hk : kk < 1/10^30) (hz : 1/100 ≤ z) :
    |A true i F s-density i v| ≤ 1/10000 := by
  have hp : 0 < kk := kAt_pos _ _
  have h₀ : 0 < C i*z-m*kk := h.sign
  have h₁ := mul_le_mul Chart.m_bounds.2.le hk.le hp.le (by norm_num)
  have h₂ := le_mul_of_one_le_left h.pos.le (C_bounds i).1
  let f := C i*z/(C i*z-m*kk)
  have he : A true i F s=f*density i z := by
    unfold A f density
    field_simp [h.pos.ne',h₀.ne',(C_pos i).ne']
  rw [he]
  refine approx hz (bounds h hk).1.le (bounds h hk).2 ?_
  have hl : 1 ≤ f := (one_le_div h₀).mpr (sub_le_self _ (mul_nonneg Chart.m_pos.le hp.le))
  have hu : f ≤ 1+1/10^16 := (div_le_iff₀ h₀).mpr (by linarith only [hz,h₁,h₂])
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]
end Mean
end
end Ring77

/-! # A bound for the ratio of the annular height to the circle coordinate -/
namespace Ring77.Ratio
open Quartic77.Fixed Real
set_option autoImplicit false
noncomputable section
variable {z F : ℝ}

theorem exact_power (hz : 0 < z) : (exp F / z)^Chart.m = kAt F z := by
  rw [div_rpow (exp_pos F).le hz.le,div_eq_iff (rpow_pos_of_pos hz _).ne',mul_comm, power F hz]
  unfold weight
  rw [← exp_mul,mul_comm]

theorem ratio (hz : 0 < z) (hk : 6/1000 ≤ kAt F z) (hh : kAt F z ≤ 15) :
    998/1000 ≤ exp F / z ∧ exp F / z ≤ 1002/1000 := by
  have he : (↑(100*27:ℕ):ℝ) ≤ Chart.m := by norm_num; linarith only [Chart.m_bounds.1]
  have h1 : (998/1000:ℝ)^Chart.m < 6/1000 := by
    calc
      _ ≤ (998/1000:ℝ)^(100*27:ℕ) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
      _ ≤ (82/100:ℝ)^27 := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ < _ := by norm_num
  have h2 : 15 < (1002/1000:ℝ)^Chart.m := by
    calc
      _ < (12/10:ℝ)^27 := by norm_num
      _ ≤ (1002/1000:ℝ)^(100*27:ℕ) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ _ := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le (by norm_num) he
  constructor
  · by_contra! h
    rw [← exact_power hz] at hk
    exact (not_lt_of_ge hk) ((rpow_le_rpow (by positivity) h.le Chart.m_pos.le).trans_lt h1)
  · by_contra! h
    rw [← exact_power hz] at hh
    exact (not_lt_of_ge hh) (h2.trans_le (rpow_le_rpow (by norm_num) h.le Chart.m_pos.le))
end
end Ring77.Ratio

/-! # Cancellation in the scaled outer periods and their slopes -/
namespace Ring77.Outer
open Quartic77.Fixed
open Low77 (a b c beta H_eq powers₁ powers₂)
noncomputable section
set_option autoImplicit false
local notation "m" => Chart.m
variable {F s : ℝ} {i : Bool}

def quad (i : Bool) (z : ℝ) := (c i+beta i)*z^2
def poly (i : Bool) (z : ℝ) := a i+b i*z+quad i z
def factor (u i : Bool) (z r : ℝ) :=
  if u then (a i-quad i z-r*poly i z)/(1-r/m) else poly i z
def rho (i : Bool) (F s : ℝ) := C i*Z false i F s/k false i F s
def scaled (u i : Bool) (F s : ℝ) :=
  if u then m*Real.exp F*(A false i F s+outer i F s) else Real.exp F*outer i F s

private theorem cancellation (i : Bool) (z : ℝ) :
    m*poly i z-H i z=a i-quad i z := by
  rw [H_eq,poly]
  unfold quad beta
  field_simp [show m+1 ≠ 0 by linarith only [Chart.m_pos]]
  ring

theorem equation (u : Bool) (hr : Root false i F s (Z false i F s)) :
    scaled u i F s =
      (Real.exp F/Z false i F s)*factor u i (Z false i F s) (rho i F s)/k false i F s := by
  let z := Z false i F s
  let l := k false i F s
  have hz : 0 < z := hr.pos
  have hl : 0 < l := kAt_pos _ _
  have hm := Chart.m_pos
  have hn : C i*z-m*l < 0 := hr.sign
  have hw : z^m*l=weight F := power F hz
  have hv : outer i F s=poly i z/(z*l) := by
    change P i z/weight F=_
    rw [P,← hw,powers₁ hz,powers₂ hz,poly,quad]
    field_simp [hz.ne',hl.ne',(Real.rpow_pos_of_pos hz (m-2)).ne']
    ring
  cases u
  · change Real.exp F*outer i F s=(Real.exp F/z)*poly i z/l
    rw [hv]
    ring
  · change m*Real.exp F*(H i z/(z*(C i*z-m*l))+outer i F s) =
      (Real.exp F/z)*((a i-quad i z-C i*z/l*poly i z)/(1-C i*z/l/m))/l
    rw [hv,← cancellation]
    have ht : m*l-C i*z ≠ 0 := by linarith only [hn]
    have hh : 1-C i*z/l/m=(m*l-C i*z)/(m*l) := by field_simp
    rw [hh,show C i*z-m*l=-(m*l-C i*z) by ring]
    generalize ha : m*l-C i*z = v at ht ⊢
    field_simp [hz.ne',hl.ne',ht,hm.ne']
    rw [← ha]
    ring

theorem upper_k (hr : Root false i F s (Z false i F s)) (hs : |s| ≤ 1) :
    k false i F s ≤ 15 := by
  have hv := mul_nonneg (Low77.C_pos i).le hr.pos.le
  have h := hr.eqn
  change _+k false i F s = _ at h
  have hu := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,one_pow] at hu
  have hdelta : 0 ≤ (Data.q:ℝ)-Data.p := by
    linarith only [Chart.p_bounds.2,Chart.q_bounds.1]
  cases i
  · change _ = (Data.p:ℝ)-1+((Data.q:ℝ)-Data.p)*s^2 at h
    linarith only [h,hv,Chart.q_bounds.2,mul_le_mul_of_nonneg_left hu hdelta]
  · change _ = (Data.q:ℝ)-1+(-((Data.q:ℝ)-Data.p))*s^2 at h
    linarith only [h,hv,Chart.q_bounds.2,mul_nonneg hdelta (sq_nonneg s)]

theorem tilt (hr : Root false i F s (Z false i F s))
    (hk : 6/1000 < k false i F s) (hs : |s| ≤ 1) :
    998/1000 ≤ Real.exp F/Z false i F s ∧ Real.exp F/Z false i F s ≤ 1002/1000 :=
  Ratio.ratio hr.pos hk.le (upper_k hr hs)

theorem z_bound (hr : Root false i F s (Z false i F s))
    (hk : 6/1000 < k false i F s) (hs : |s| ≤ 1) :
    Z false i F s ≤ 101/100*Real.exp F := by
  have h := (le_div_iff₀ hr.pos).mp (tilt hr hk hs).1
  linarith only [h,hr.pos]

theorem rho_pos (hr : Root false i F s (Z false i F s)) : 0 < rho i F s :=
  div_pos (mul_pos (Low77.C_pos i) hr.pos) (kAt_pos _ _)
end
end Ring77.Outer

/-! # Integration and comparison on the interval between contacts -/
namespace Ring77
open Set MeasureTheory Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {F L R : ℝ}
namespace Estimates
theorem enclosure {f : ℝ → ℝ} {lo hi : ℝ} (hc : ContinuousOn f (Icc L R)) (ho : L ≤ R)
    (h : ∀ s ∈ Icc L R, lo ≤ f s ∧ f s ≤ hi) :
    (R-L)*lo ≤ (∫ s in L..R, f s) ∧ (∫ s in L..R, f s) ≤ (R-L)*hi := by
  have hh : IntervalIntegrable f volume L R := hc.intervalIntegrable_of_Icc ho
  have hl := intervalIntegral.integral_mono_on ho intervalIntegrable_const hh
    (fun s hs => (h s hs).1)
  have hu := intervalIntegral.integral_mono_on ho hh intervalIntegrable_const
    (fun s hs => (h s hs).2)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  exact ⟨hl,hu⟩

theorem difference {f g : ℝ → ℝ} {M : ℝ} (hf : ContinuousOn f (Icc L R)) (hg : ContinuousOn g (Icc L R))
    (ho : L ≤ R) (h : ∀ s ∈ Icc L R, |f s-g s| ≤ M) :
    |(∫ s in L..R, f s) - (∫ s in L..R, g s)| ≤ M*(R-L) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc ho) (hg.intervalIntegrable_of_Icc ho)]
  have hh : uIoc L R ⊆ Icc L R := by rw [uIoc_of_le ho]; exact Ioc_subset_Icc_self
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => f s-g s)
    (fun s hs => h s (hh hs))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ho)] using hu


variable {b i : Bool} (hf : F ∈ band)
include hf
theorem z_cont : ContinuousOn (Z b i F) (interval b i F) := by
  intro s hs
  have hc := (axis b i hf hs).1.smooth.continuousAt
  have hd : ContinuousAt (fun t => (F,t)) s := by fun_prop
  exact (hc.comp (f:=fun t => (F,t)) hd).continuousWithinAt

theorem a_cont : ContinuousOn (A b i F) (interval b i F) := by
  have hz := z_cont (b:=b) (i:=i) hf
  have hk : ContinuousOn (k b i F) (interval b i F) := by
    have hl := hz.log (fun s hs => (axis b i hf hs).1.pos.ne')
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_const.sub hl))
  have ht : ContinuousOn (fun s => H i (Z b i F s)) (interval b i F) :=
    (Low77.H_cont i).comp_continuousOn hz
  refine ht.div (hz.mul ((continuousOn_const.mul hz).sub (continuousOn_const.mul hk))) ?_
  intro s hs
  have he := (axis b i hf hs).1
  exact mul_ne_zero he.pos.ne' he.nonzero

theorem d_cont : ContinuousOn (D i F) (interval true i F) :=
  (((Low77.P_cont i).comp (Low77.B_cont i)).continuousOn.sub
    ((Low77.P_cont i).comp_continuousOn (z_cont hf))).div_const _

theorem outer_cont : ContinuousOn (outer i F) (interval false i F) :=
  ((Low77.P_cont i).comp_continuousOn (z_cont hf)).div_const _

theorem scaled_cont (u i : Bool) : ContinuousOn (Outer.scaled u i F) (interval false i F) := by
  cases u
  · exact continuousOn_const.mul (outer_cont hf)
  · exact continuousOn_const.mul ((a_cont hf).add (outer_cont hf))

omit hf in
theorem scaled_v : mass false (Outer.scaled false) F=Real.exp F*mass false outer F := by
  simp only [mass,axisMass,Outer.scaled,Bool.false_eq_true,↓reduceIte,intervalIntegral.integral_const_mul]
  ring

theorem scaled_d : mass false (Outer.scaled true) F =
    Chart.m*Real.exp F*(mass false (A false) F + mass false outer F) := by
  have ha (i : Bool) : IntervalIntegrable (A false i F) volume (X i (x false false F)) (X i (x false true F)) :=
    (a_cont hf).intervalIntegrable_of_Icc (interval_order false i hf).le
  have hb (i : Bool) : IntervalIntegrable (outer i F) volume (X i (x false false F)) (X i (x false true F)) :=
    (outer_cont hf).intervalIntegrable_of_Icc (interval_order false i hf).le
  simp only [mass,axisMass,Outer.scaled,↓reduceIte,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (ha true) (hb true),intervalIntegral.integral_add (ha false) (hb false)]
  ring
end Estimates
end
end Ring77
