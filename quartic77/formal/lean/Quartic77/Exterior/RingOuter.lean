import Quartic77.Exterior.RingMean
import Quartic77.Exterior.RingKernels

/-! # Outer density versus elementary comparison kernels -/

namespace Ring77.Outer
open Low77.Bounds Quartic77.Fixed Set
open _root_.Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

def fstI (i : Bool) := if i then a3I else a0I
def sndI (i : Bool) := if i then a4I else a1I
def topI (i : Bool) := if i then a5I else a2I
def tiltI := intI 998 1002 1000
def zI (n : Bool) := if n then intI 0 11 (10^8) else intI 0 4 1000
def rI (n i : Bool) := if n then intI 0 2 10000 else if i then intI 0 7 1 else intI 0 68 100
def quadI (n i : Bool) := ((topI i).add (betaI (topI i))).mul (sqI (zI n))
def polyI (n i : Bool) := ((fstI i).add ((sndI i).mul (zI n))).add (quadI n i)
def denomI (n i : Bool) := subI (numI 1) (divI (rI n i) mI)
def facI (n t i : Bool) := if t then
  divI (subI (subI (fstI i) (quadI n i)) ((rI n i).mul (polyI n i))) (denomI n i)
  else polyI n i

private theorem facF {n i : Bool} {z r : ℝ} (t : Bool) (hz : Fit (zI n) z) (hr : Fit (rI n i) r) :
    Fit (facI n t i) (factor t i z r) := by
  have h1 : Fit (fstI i) (Low77.a i) := by cases i <;> first | exact a0F | exact a3F
  have h2 : Fit (sndI i) (Low77.b i) := by cases i <;> first | exact a1F | exact a4F
  have h3 : Fit (topI i) (Low77.c i) := by cases i <;> first | exact a2F | exact a5F
  have hβ : Fit (betaI (topI i)) (Low77.beta i) := by cases i <;> first | exact betaf | exact betat
  have hq : Fit (quadI n i) (quad i z) := (h3.add hβ).mul hz.sq
  have hp : Fit (polyI n i) (poly i z) := (h1.add (h2.mul hz)).add hq
  cases t
  · exact hp
  · exact ((h1.sub hq).sub (hr.mul hp)).div (oneF.sub (hr.div mF (by decide +kernel)))
      (by cases i <;> cases n <;> decide +kernel)

def cutoff (n : Bool) : ℝ := if n then 1/10^7 else 39/10^4

variable {F s : ℝ} {i n : Bool}
local notation "z" => Z false i F s
local notation "r" => rho i F s
local notation "κ" => k false i F s
local notation "η" => Real.exp F/z

private theorem inputs (h : Root false i F s z) (hk : 6/1000 < κ) (hs : |s| ≤ 1)
    (ht : Real.exp F ≤ cutoff n) : Fit tiltI η ∧ Fit (zI n) z ∧ Fit (rI n i) r := by
  have hp : 0 < κ := kAt_pos _ _
  have hz := z_bound h hk hs
  have hq : C i ≤ 105/10 := by
    cases i
    · exact (Chart.p_bounds.2.le.trans (by norm_num))
    · exact Chart.q_bounds.2.le
  have hu := mul_le_mul_of_nonneg_right hq h.pos.le
  have hr := rho_pos h
  refine ⟨intF _ _ _ (by norm_num) (by push_cast; exact tilt h hk hs),?_⟩
  cases n
  · change _ ≤ 39/10^4 at ht
    have hx : z ≤ 4/1000 := by linarith only [hz,ht]
    refine ⟨intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [h.pos,hx]),?_⟩
    have hw : r ≤ 7 := (div_le_iff₀ hp).mpr (by linarith only [hu,hx,hk])
    cases i
    · have hb : C false ≤ 1014/1000 := Peak77.p_bounds.2.le
      have hw' : rho false F s ≤ 68/100 := (div_le_iff₀ hp).mpr
        (by linarith only [mul_le_mul_of_nonneg_right hb h.pos.le,hx,hk])
      exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hr,hw'])
    · exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hr,hw])
  · change _ ≤ 1/10^7 at ht
    have hx : z ≤ 11/10^8 := by linarith only [hz,ht]
    have hw : r ≤ 2/10000 := (div_le_iff₀ hp).mpr (by linarith only [hu,hx,hk])
    refine ⟨intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [h.pos,hx]),?_⟩
    exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hr,hw])

theorem coord_bound (hf : F ∈ band) (hs : s ∈ interval false i F) : |s| ≤ 998/1000 := by
  cases i <;> rw [abs_le]
  · have hr := outer_w hf
    constructor <;> linarith only [hr.1,hr.2.2.2,hs.1,hs.2]
  · have hr := outer_u hf
    constructor <;> linarith only [hr.1,hr.2.2.2,hs.1,hs.2]

private theorem data (hf : F ∈ band) (hs : s ∈ interval false i F) (ht : Real.exp F ≤ cutoff n) :
    Fit tiltI η ∧ Fit (zI n) z ∧ Fit (rI n i) r :=
  inputs (axis false i hf hs).1 (axis false i hf hs).2.2 ((coord_bound hf hs).trans (by norm_num)) ht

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

theorem w_large (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 39/10^4) (hs : s ∈ interval false false F) :
    0/10*base s ≤ scaled t false F s ∧ scaled t false F s ≤ 9/10*base s := by
  obtain ⟨hp,hz,hr⟩ := data (n:=false) hf hs ht
  have h := ((hp.mul (facF (i:=false) t hz hr)).mul (oneF.add hr)).range
    0 9 10 (by cases t <;> decide +kernel)
  push_cast at h
  have hb : 0 ≤ base s := (one_div_pos.mpr (base_pos s)).le
  rw [as_base t (axis false false hf hs).1]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hb; linarith only [h.1]
  · apply mul_le_mul_of_nonneg_right _ hb; linarith only [h.2]

theorem w_small (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 1/10^7) (hs : s ∈ interval false false F) :
    4630/10000*base s ≤ scaled t false F s ∧ scaled t false F s ≤ 4652/10000*base s := by
  obtain ⟨hp,hz,hr⟩ := data (n:=true) hf hs ht
  have h := ((hp.mul (facF (i:=false) t hz hr)).mul (oneF.add hr)).range
    4630 4652 10000 (by cases t <;> decide +kernel)
  push_cast at h
  have hb : 0 ≤ base s := (one_div_pos.mpr (base_pos s)).le
  rw [as_base t (axis false false hf hs).1]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hb; linarith only [h.1]
  · apply mul_le_mul_of_nonneg_right _ hb; linarith only [h.2]

end
section
local notation "zz" => Z false true F s
local notation "rr" => rho true F s
local notation "ll" => k false true F s

theorem u_large (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 39/10^4) (hs : s ∈ interval false true F) :
    |scaled t true F s| ≤ (if t then 15 else 2) := by
  obtain ⟨hp,hz,hr⟩ := data (n:=false) hf hs ht
  have hk : 6/1000 < ll := (axis false true hf hs).2.2
  have hκ : 0 < ll := kAt_pos _ _
  have ha := hp.mul (facF (i:=true) t hz hr)
  rw [equation t (axis false true hf hs).1,abs_div,abs_of_pos hκ,div_le_iff₀ hκ,abs_le]
  cases t
  · have h := ha.range (-12) 12 1000 (by decide +kernel)
    push_cast at h
    simp only [Bool.false_eq_true,if_false]
    constructor <;> linarith only [h.1,h.2,hk]
  · have h := ha.range (-90) 90 1000 (by decide +kernel)
    push_cast at h
    simp only [if_true]
    constructor <;> linarith only [h.1,h.2,hk]

theorem u_small (t : Bool) (hf : F ∈ band) (ht : Real.exp F ≤ 1/10^7) (hs : s ∈ interval false true F) :
    0 ≤ scaled t true F s ∧ scaled t true F s ≤ 1/750*kernel s := by
  obtain ⟨hp,hz,hr⟩ := data (n:=true) hf hs ht
  have h := (hp.mul (facF (i:=true) t hz hr)).range 0 12 1000 (by cases t <;> decide +kernel)
  push_cast at h
  have hx := axis false true hf hs
  have hκ : 0 < ll := kAt_pos _ _
  have ha := abs_le.mp (coord_bound hf hs)
  have hb : 0 < 1-s^2 := by nlinarith only [ha.1,ha.2]
  have hu : 9*(1-s^2) ≤ ll := by
    have he := hx.1.eqn
    change Peak77.q*zz+ll=Peak77.q-1+(-(Peak77.q-Peak77.p))*s^2 at he
    have hq : 9 ≤ Peak77.q-Peak77.p := by linarith only [Peak77.q_bounds.1,Peak77.p_bounds.2]
    have hδ := mul_le_mul_of_nonneg_right hq hb.le
    have hl := z_bound hx.1 hx.2.2 ((coord_bound hf hs).trans (by norm_num))
    linarith only [he,hδ,Peak77.p_bounds.1,ht,hl,mul_le_mul_of_nonneg_right Peak77.q_bounds.2.le hx.1.pos.le]
  rw [equation t hx.1]
  refine ⟨div_nonneg (by linarith only [h.1]) hκ.le,?_⟩
  rw [kernel,mul_one_div,div_le_div_iff₀ hκ hb]
  linarith only [mul_le_mul_of_nonneg_right h.2 hb.le,hu]

end
end
end Ring77.Outer
