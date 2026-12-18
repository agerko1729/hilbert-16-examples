import Quartic77.Exterior.RingScale
import Quartic77.Macro.Levels

/-! # The annular outer arc between the two smaller and the largest zero

Bounding its positive and negative coordinate integrals separately would
lose the small margin near the lower end. For heights through 0.00004
we bound the negative integral by an arctangent on a fixed enclosing
interval. The leading wall contribution compensates most of this bound.
-/
namespace Ring77.Upper
open Quartic77.Fixed Low77.Bounds Low77.Fractions.Bound OuterEnd
open Low77.Fractions (root l0 l1)
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F s : ℝ} {i j : Bool}

private def tipI (j : Bool) :=
  if j then intI 9589500 9589988 10000000 else intI (-9589988) (-9589500) 10000000

private theorem tipF (h : Hit false j F s) (ht : Real.exp F ≤ 4/10^5) : Fit (tipI j) s := by
  have hr := (ratioF (narrow:=false) h h.outerFit).range 9 11 10 (by cases j <;> decide +kernel)
  push_cast at hr
  have he := abs_le.mp h.outer_dist
  have hp := rootF.range 9589984 9589985 (10^7) (by decide +kernel)
  push_cast at hp
  have hv : Q s ≤ 45/10^6 := by linarith only [(le_div_iff₀ h.pos).mp hr.1,ht]
  have hz := h.pos
  rw [Low77.Q_eq] at hz
  change 0 < 1-Peak77.d^2-s^2 at hz
  have hs : -(9589988/10^7) ≤ s ∧ s ≤ 9589988/10^7 := by
    constructor <;> nlinarith only [Peak77.d_sharp.1,hz]
  cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at he <;>
    exact intF _ _ _ (by norm_num) (by
      push_cast
      constructor <;> linarith only [he.1,he.2,hp.1,hp.2,hs.1,hs.2,hv])

private def endI (j : Bool) :=
  let v := tipI j
  (ratioI false j).mul (subI (divI (coreI v) (nkI v)) ((l0I.mul v).add l1I))

private theorem endF (h : Hit false j F s) (ht : Real.exp F ≤ 4/10^5) :
    Fit (endI j) (lead F s) := by
  have hs := tipF h ht
  exact (ratioF (narrow:=false) h h.outerFit).mul
    (((coreF hs).div (nkF hs) (by cases j <;> decide +kernel)).sub ((l0F.mul hs).add l1F))

private theorem end_bound (hf : F ∈ band) (ht : Real.exp F ≤ 4/10^5) :
    335/100 ≤ diff false (lead F) F := by
  have h := ((endF (hit false true hf) ht).sub
    (endF (hit false false hf) ht)).range 335 344 100 (by decide +kernel)
  push_cast at h
  unfold diff
  linarith only [h.1]

open Outer

private theorem arctans (hf : F ∈ band) (ht : Real.exp F ≤ 4/10^5) :
    (∫ s in X false (x false false F)..X false (x false true F), base s) ≤ 7342/1000 := by
  have h := (XF false (tipF (hit false false hf) ht)).range (-60213) (-60210) (10^5)
    (by decide +kernel)
  have k := (XF false (tipF (hit false true hf) ht)).range 71380 71407 (10^6)
    (by decide +kernel)
  push_cast at h k
  have ha := (integral_small (L:= -60213/10^5) (R:=71407/10^6) le_rfl
    (by norm_num) (by norm_num) le_rfl).2
  rw [integral_eq] at ha ⊢
  apply le_trans _ ha
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith only [Peak77.p_bounds.1]) scale_pos.le)
  apply add_le_add <;> apply Real.arctan_strictMono.monotone <;>
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
  · linarith only [k.2]
  · linarith only [h.1]

private def edge (n : Bool) : ℝ := if n then 4/10^5 else 395/10^5
private def ZI (n : Bool) := if n then intI 0 41 (10^6) else intI 0 4 1000
private def PI (n i : Bool) :=
  ((fstI i).add ((sndI i).mul (ZI n))).add (((topI i).add (betaI (topI i))).mul (sqI (ZI n)))

private theorem polyF {n : Bool} {z : ℝ} (hz : Fit (ZI n) z) :
    Fit (PI n i) (Outer.poly i z) := by
  have h1 : Fit (fstI i) (Low77.a i) := by cases i <;> first | exact a0F | exact a3F
  have h2 : Fit (sndI i) (Low77.b i) := by cases i <;> first | exact a1F | exact a4F
  have h3 : Fit (topI i) (Low77.c i) := by cases i <;> first | exact a2F | exact a5F
  have hβ : Fit (betaI (topI i)) (Low77.beta i) := by cases i <;> first | exact betaf | exact betat
  exact (h1.add (h2.mul hz)).add ((h3.add hβ).mul hz.sq)

private theorem factorF {n : Bool} (hf : F ∈ band) (ht : Real.exp F ≤ edge n)
    (hs : s ∈ interval false i F) :
    Fit (tiltI.mul (PI n i)) ((Real.exp F/Z false i F s)*Outer.poly i (Z false i F s)) := by
  obtain ⟨h,_,hk⟩ := axis false i hf hs
  have ha : |s| ≤ 1 := (coord_bound hf hs).trans (by norm_num)
  have hz := z_bound h hk ha
  have hr : Fit tiltI (Real.exp F/Z false i F s) :=
    intF _ _ _ (by norm_num) (by push_cast; exact tilt h hk ha)
  refine hr.mul (polyF ?_)
  cases n <;> simp only [edge,Bool.false_eq_true,↓reduceIte] at ht <;>
    exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [h.pos,hz,ht])

theorem outer_height (hf : F ∈ band) : Real.exp F ≤ 395/10^5 := by
  have he := (show Low77.LogOK 395 395 100000 (-5535) (-5530) 1000
    by decide +kernel).bounds (x:=395/10^5) (by norm_num)
  push_cast at he
  apply (Real.le_log_iff_exp_le (by norm_num)).mp
  linarith only [he.1,hf.2]

private theorem u_bounds (hf : F ∈ band) (hs : s ∈ interval false true F) :
    0 ≤ scaled false true F s ∧ scaled false true F s ≤ 2 := by
  have hp := (factorF (n:=false) hf (outer_height hf) hs).range 0 12 1000 (by decide +kernel)
  push_cast at hp
  obtain ⟨h,_,hk⟩ := axis false true hf hs
  rw [equation false h]
  simp only [factor,Bool.false_eq_true,if_false]
  have hκ : 0 < k false true F s := kAt_pos _ _
  exact ⟨div_nonneg (by linarith only [hp.1]) hκ.le,
    (div_le_iff₀ hκ).mpr (by linarith only [hk,hp.2])⟩

section
local notation "zz" => Z false false F s
local notation "rr" => rho false F s
local notation "ll" => k false false F s

private theorem as_base (t : Bool) (h : Root false false F s zz) :
    scaled t false F s = ((Real.exp F/zz)*factor t false zz rr*(1+rr))*base s := by
  have he := h.eqn
  change Peak77.p*zz+ll=Peak77.p-1+(Peak77.q-Peak77.p)*s^2 at he
  have hp : 0 < ll := kAt_pos _ _
  have hh : (1+rr)*base s = 1/ll := by
    change (1+Peak77.p*zz/ll)*(1/(Peak77.p-1+(Peak77.q-Peak77.p)*s^2))=_
    rw [← he]
    have hp' : 0 < Peak77.p*zz+ll := he.symm ▸ base_pos s
    field_simp
    ring
  rw [equation t h,mul_assoc _ (1+rr),hh]
  ring


private theorem w_bounds {n : Bool} (hf : F ∈ band) (ht : Real.exp F ≤ edge n)
    (hs : s ∈ interval false false F) :
    0 ≤ scaled false false F s ∧
      scaled false false F s ≤ (if n then 469/1000 else 9/10)*base s := by
  obtain ⟨h,_,hk⟩ := axis false false hf hs
  have ha : |s| ≤ 1 := (coord_bound hf hs).trans (by norm_num)
  have hz := z_bound h hk ha
  have hp := factorF hf ht hs
  have hc : C false ≤ 1014/1000 := Peak77.p_bounds.2.le
  have hu := mul_le_mul_of_nonneg_right hc h.pos.le
  have hv := rho_pos h
  have hκ : 0 < ll := kAt_pos _ _
  rw [as_base false h]
  simp only [factor,Bool.false_eq_true,if_false]
  have hx : 0 ≤ base s := (one_div_pos.mpr (base_pos s)).le
  have hm : 0 ≤ 1+rr := by linarith only [hv]
  cases n
  · have a := hp.range 0 49 100 (by decide +kernel)
    push_cast at a
    change _ ≤ 395/10^5 at ht
    have hb : rr ≤ 7/10 := (div_le_iff₀ hκ).mpr (by linarith only [hu,hz,ht,hk])
    refine ⟨mul_nonneg (mul_nonneg (by linarith only [a.1]) hm) hx,
      mul_le_mul_of_nonneg_right ?_ hx⟩
    simp only [Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_right a.2 hm,hb]
  · have a := hp.range 0 4652 10000 (by decide +kernel)
    push_cast at a
    change _ ≤ 4/10^5 at ht
    have hb : rr ≤ 7/1000 := (div_le_iff₀ hκ).mpr (by linarith only [hu,hz,ht,hk])
    refine ⟨mul_nonneg (mul_nonneg (by linarith only [a.1]) hm) hx,
      mul_le_mul_of_nonneg_right ?_ hx⟩
    simp only [if_true]
    linarith only [mul_le_mul_of_nonneg_right a.2 hm,hb]

end

private theorem mass_bounds {n : Bool} (hf : F ∈ band) (ht : Real.exp F ≤ edge n) :
    -(if n then 345/100 else 11) ≤ mass false (scaled false) F ∧
      mass false (scaled false) F ≤ 4 := by
  have hu := Estimates.enclosure (Estimates.scaled_cont hf false true) (interval_order false true hf).le
    (fun _ hs => u_bounds hf hs)
  have he := outer_u hf
  have h := (interval_order false false hf).le
  have hl := intervalIntegral.integral_nonneg (μ:=volume) h (fun _ hs => (w_bounds hf ht hs).1)
  have hb := (base_cont.intervalIntegrable (μ:=volume) (X false (x false false F))
    (X false (x false true F))).const_mul (if n then 469/1000 else 9/10)
  have hh := intervalIntegral.integral_mono_on h
    ((Estimates.scaled_cont hf false false).intervalIntegrable_of_Icc h) hb
    (fun _ hs => (w_bounds hf ht hs).2)
  rw [intervalIntegral.integral_const_mul] at hh
  unfold mass axisMass
  refine ⟨?_,by linarith only [hu.2,hl,he.1,he.2.2.2]⟩
  cases n
  · simp only [Bool.false_eq_true,if_false] at hh ⊢
    linarith only [hu.1,hh,integral_bound (X false (x false false F)) (X false (x false true F))]
  · simp only [if_true] at hh ⊢
    linarith only [hu.1,hh,arctans hf ht]

theorem tail_mid (hf : F ∈ band) (ht : Real.exp F ≤ 4/10^5) :
    -(1/10) ≤ tail false F := by
  have h := (mass_bounds (n:=true) hf ht).1
  simp only [tail,Bool.false_eq_true,↓reduceIte] at h ⊢
  linarith only [h,end_bound hf ht]

theorem tail_all (hf : F ∈ band) : |tail false F| ≤ 8 := by
  obtain ⟨hl,hr⟩ := mass_bounds (n:=false) hf (outer_height hf)
  obtain ⟨hu,hv⟩ := lead_large hf
  simp only [tail,Bool.false_eq_true,↓reduceIte,abs_le] at hl ⊢
  constructor <;> linarith only [hl,hr,hu,hv]

end
end Ring77.Upper
