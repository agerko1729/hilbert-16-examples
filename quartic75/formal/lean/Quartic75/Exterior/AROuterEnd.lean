import Quartic75.Exterior.ARInnerCut

/-! # The rational singularity of the two outer wall terms -/
namespace RingChord.OuterEnd
open Quartic75 LowChord.Bounds LowChord.Fractions.Bound
open LowChord (epX)
open LowChord.Fractions (l0 l1 root)
open Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F s : ℝ} {j narrow : Bool} {v : Box}

def xI (narrow j : Bool) :=
  if narrow then if j then intI 96622 96627 100000 else intI (-96627) (-96622) 100000
  else outerI j

def nkI (v : Box) := (aI.mul (subI v (EI false))).mul (subI v (EI true))
def logI (narrow j : Bool) :=
  if j then if narrow then intI (-177) (-175) 100 else intI (-185) (-175) 100
  else intI 139 141 100
def expI (v : Box) : Box :=
  ⟨((numI 1).add v).lo,(divI (numI 1) (subI (numI 1) v)).hi⟩
def ratioI (narrow j : Bool) := expI (divI (logI narrow j) mI)

theorem nkF (h : Fit v s) : Fit (nkI v) (-K s) := by
  rw [LowChord.K_split,show -(Dyadic.Contact.a*(s-epX false)*(epX true-s)) =
    Dyadic.Contact.a*(s-epX false)*(s-epX true) by ring]
  exact (aF.mul (h.sub (EF false))).mul (h.sub (EF true))

theorem logF (h : Fit (xI narrow j) s) : Fit (logI narrow j) (Real.log (-K s)) := by
  have k := nkF h
  cases j
  · exact InnerCut.log_fit k 403 407 100 139 141 100
      (by cases narrow <;> decide +kernel) (by decide +kernel)
  · cases narrow
    · exact InnerCut.log_fit k 160 173 1000 (-185) (-175) 100 (by decide +kernel) (by decide +kernel)
    · exact InnerCut.log_fit k 171 173 1000 (-177) (-175) 100 (by decide +kernel) (by decide +kernel)

/-- Use the tangent bounds at zero for both the exponential and its reciprocal. -/
theorem expF (h : Fit v s) (hp : 0 < (subI (numI 1) v).lo) : Fit (expI v) (Real.exp s) := by
  have hl : 1+s ≤ Real.exp s := by linarith only [Real.add_one_le_exp s]
  have hr : Real.exp s ≤ 1/(1-s) := by
    apply (le_div_iff₀ ((oneF.sub h).pos hp)).mpr
    calc
      _ ≤ Real.exp s*Real.exp (-s) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-s)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact ⟨(oneF.add h).1.trans (mul_le_mul_of_nonneg_left hl Dyadic.S_pos.le),
    (mul_le_mul_of_nonneg_left hr Dyadic.S_pos.le).trans (oneF.div (oneF.sub h) hp).2⟩

theorem ratioF (h : Hit false j F s) (hs : Fit (xI narrow j) s) :
    Fit (ratioI narrow j) (Real.exp F/Q s) := by
  have he : Real.log (Q s)+Real.log (K s)/Chart.m = F := h.level
  rw [← he,Real.exp_add,Real.exp_log h.pos,mul_div_cancel_left₀ _ h.pos.ne',
    ← Real.log_neg_eq_log (K s)]
  exact expF ((logF hs).div mF (by decide +kernel)) (by cases narrow <;> cases j <;> decide +kernel)

theorem smallFit (h : Hit false j F s) (hs : Real.exp F ≤ 1/10^5) : Fit (xI true j) s := by
  have hr := (ratioF (narrow := false) h h.outerFit).range 1 3 2 (by cases j <;> decide +kernel)
  push_cast at hr
  have hq : Q s ≤ 2/10^5 := by linarith only [(le_div_iff₀ h.pos).mp hr.1,hs]
  have he := abs_le.mp (h.outer_dist.trans hq)
  have hp := rootF.range 966245 966248 (10^6) (by decide +kernel)
  push_cast at hp
  cases j <;> simp only [Bool.false_eq_true,↓reduceIte] at he <;>
    exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [he.1,he.2,hp.1,hp.2])

def lead (F s : ℝ) := Real.exp F/Q s*(core s/(-K s)-(l0*s+l1))
def rate (F s : ℝ) := Chart.m*(Real.exp F/Q s)*(core s/(-K s)-(Data.g:ℝ))

def leadI (narrow j : Bool) :=
  let v := xI narrow j
  (ratioI narrow j).mul (subI (divI (coreI v) (nkI v)) ((l0I.mul v).add l1I))
def rateI (narrow j : Bool) :=
  let v := xI narrow j
  (mI.mul (ratioI narrow j)).mul (subI (divI (coreI v) (nkI v)) gI)

theorem leadF (h : Hit false j F s) (hs : Fit (xI narrow j) s) : Fit (leadI narrow j) (lead F s) :=
  (ratioF h hs).mul (((coreF hs).div (nkF hs)
    (by cases narrow <;> cases j <;> decide +kernel)).sub ((l0F.mul hs).add l1F))

theorem rateF (h : Hit false j F s) (hs : Fit (xI narrow j) s) : Fit (rateI narrow j) (rate F s) :=
  (mF.mul (ratioF h hs)).mul (((coreF hs).div (nkF hs)
    (by cases narrow <;> cases j <;> decide +kernel)).sub gF)

theorem lead_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^5) :
    177/100 ≤ diff false (lead F) F ∧ diff false (lead F) F ≤ 181/100 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((leadF b (smallFit b hs)).sub (leadF a (smallFit a hs))).range 177 181 100
    (by decide +kernel)
  push_cast at h
  exact h

theorem rate_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^5) :
    174/100 ≤ diff false (rate F) F ∧ diff false (rate F) F ≤ 184/100 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((rateF b (smallFit b hs)).sub (rateF a (smallFit a hs))).range 174 184 100
    (by decide +kernel)
  push_cast at h
  exact h

theorem lead_large (hf : F ∈ band) :
    17/10 ≤ diff false (lead F) F ∧ diff false (lead F) F ≤ 19/10 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((leadF (narrow := false) b b.outerFit).sub
    (leadF (narrow := false) a a.outerFit)).range 17 19 10 (by decide +kernel)
  push_cast at h
  exact h

theorem rate_large (hf : F ∈ band) :
    1 ≤ diff false (rate F) F ∧ diff false (rate F) F ≤ 25/10 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((rateF (narrow := false) b b.outerFit).sub
    (rateF (narrow := false) a a.outerFit)).range 10 25 10 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2]

#print axioms lead_small
#print axioms rate_large
end
end RingChord.OuterEnd
