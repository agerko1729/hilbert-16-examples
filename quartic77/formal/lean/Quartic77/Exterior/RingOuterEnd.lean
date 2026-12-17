import Quartic77.Exterior.RingSlope
import Quartic77.Macro.LOShift

/- Adapted from Quartic75.Exterior.ARPoints, AROuterEnd and AROuterCut. -/
/-! # Axis coordinates at the four wall contacts -/
namespace Ring77
open Quartic77.Fixed Set Low77.Bounds
open Low77 (epX)
noncomputable section
set_option autoImplicit false
variable {j : Bool} {F s : ℝ}

theorem innerFit (hs : |s-epX j| ≤ 1/10^30) : Fit (stripI j) s := by
  have h : Fit (intI (-1) 1 (10^30)) (s-epX j) :=
    intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2])
  have h' := h.add (EF j)
  rw [sub_add_cancel] at h'
  exact h'.mono _ (by cases j <;> decide +kernel)

theorem window_u (hf : F ∈ band) :
    -16007/10^6 ≤ X true (x true false F) ∧ X true (x true false F) ≤ -16004/10^6 ∧
      973048/10^6 ≤ X true (x true true F) ∧ X true (x true true F) ≤ 973051/10^6 := by
  have h := (XF true (innerFit (hit true false hf).inner_dist)).range (-16007) (-16004) (10^6)
    (by decide +kernel)
  have k := (XF true (innerFit (hit true true hf).inner_dist)).range 973048 973051 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

theorem window_w (hf : F ∈ band) :
    -308693/10^6 ≤ X false (x true false F) ∧ X false (x true false F) ≤ -308690/10^6 ∧
      62252/10^6 ≤ X false (x true true F) ∧ X false (x true true F) ≤ 62256/10^6 := by
  have h := (XF false (innerFit (hit true false hf).inner_dist)).range (-308693) (-308690) (10^6)
    (by decide +kernel)
  have k := (XF false (innerFit (hit true true hf).inner_dist)).range 62252 62256 (10^6)
    (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

def outerI (j : Bool) := if j then intI 9557 9591 10000 else intI (-9591) (-9557) 10000

theorem Hit.outerFit (h : Hit false j F s) : Fit (outerI j) s := by
  have h₁ : Q s < 6/1000 := h.edge.1
  have h₂ := h.pos
  rw [Low77.Q_eq,← sq_abs s] at h₁ h₂
  change 1-Peak77.d^2-|s|^2 < 6/1000 at h₁
  change 0 < 1-Peak77.d^2-|s|^2 at h₂
  have hl : 9557/10000 ≤ |s| ∧ |s| ≤ 9591/10000 := by
    constructor <;> nlinarith only [h₁,h₂,Peak77.d_sharp.1,Peak77.d_sharp.2,abs_nonneg s]
  cases j
  · rw [abs_of_neg (show s < 0 from h.side)] at hl
    exact intF _ _ _ (by norm_num) (by push_cast; constructor <;> linarith only [hl.1,hl.2])
  · rw [abs_of_pos (show 0 < s from h.side)] at hl
    exact intF _ _ _ (by norm_num) (by push_cast; exact hl)

theorem outer_u (hf : F ∈ band) :
    -81/100 ≤ X true (x false false F) ∧ X true (x false false F) ≤ -79/100 ∧
      99/100 ≤ X true (x false true F) ∧ X true (x false true F) ≤ 998/1000 := by
  have h := (XF true (hit false false hf).outerFit).range (-81) (-79) 100 (by decide +kernel)
  have k := (XF true (hit false true hf).outerFit).range 990 998 1000 (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

theorem outer_w (hf : F ∈ band) :
    -61/100 ≤ X false (x false false F) ∧ X false (x false false F) ≤ -59/100 ∧
      70/1000 ≤ X false (x false true F) ∧ X false (x false true F) ≤ 72/1000 := by
  have h := (XF false (hit false false hf).outerFit).range (-61) (-59) 100 (by decide +kernel)
  have k := (XF false (hit false true hf).outerFit).range 70 72 1000 (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]



end
end Ring77

/-! # The rational singularity of the two outer wall terms -/
namespace Ring77.OuterEnd
open Quartic77.Fixed Low77.Bounds Low77.Fractions.Bound
open Low77 (epX)
open Low77.Fractions (l0 l1 root)
open _root_.Dyadic (Box)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F s : ℝ} {j narrow : Bool} {v : Box}

def xI (narrow j : Bool) :=
  if narrow then if j then intI 9589981 9589988 10000000 else intI (-9589988) (-9589981) 10000000
  else outerI j

def nkI (v : Box) := (aI.mul (subI v (EI false))).mul (subI v (EI true))
def logI (narrow j : Bool) :=
  if j then if narrow then intI (-27881) (-27879) 10000 else intI (-294) (-277) 100
  else if narrow then intI 12382 12384 10000 else intI 123 125 100
def expI (v : Box) : Box :=
  ⟨((numI 1).add v).lo,(divI (numI 1) (subI (numI 1) v)).hi⟩
def ratioI (narrow j : Bool) := expI (divI (logI narrow j) mI)

theorem nkF (h : Fit v s) : Fit (nkI v) (-K s) := by
  rw [Low77.K_split,show -(Quartic77.Fixed.Dyadic.Contact.a*(s-epX false)*(epX true-s)) =
    Quartic77.Fixed.Dyadic.Contact.a*(s-epX false)*(s-epX true) by ring]
  exact (aF.mul (h.sub (EF false))).mul (h.sub (EF true))

theorem logF (h : Fit (xI narrow j) s) : Fit (logI narrow j) (Real.log (-K s)) := by
  have k := nkF h
  cases j <;> cases narrow
  · exact log_fit k 343 346 100 123 125 100 (by decide +kernel) (by decide +kernel)
  · exact log_fit k 344966 344967 100000 12382 12384 10000 (by decide +kernel) (by decide +kernel)
  · exact log_fit k 535 619 10000 (-294) (-277) 100 (by decide +kernel) (by decide +kernel)
  · exact log_fit k 61542 61545 1000000 (-27881) (-27879) 10000 (by decide +kernel) (by decide +kernel)

/-- Use the tangent bounds at zero for both the exponential and its reciprocal. -/
theorem expF (h : Fit v s) (hp : 0 < (subI (numI 1) v).lo) : Fit (expI v) (Real.exp s) := by
  have hl : 1+s ≤ Real.exp s := by linarith only [Real.add_one_le_exp s]
  have hr : Real.exp s ≤ 1/(1-s) := by
    apply (le_div_iff₀ ((oneF.sub h).pos hp)).mpr
    calc
      _ ≤ Real.exp s*Real.exp (-s) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (-s)]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact ⟨(oneF.add h).1.trans (mul_le_mul_of_nonneg_left hl _root_.Dyadic.S_pos.le),
    (mul_le_mul_of_nonneg_left hr _root_.Dyadic.S_pos.le).trans (oneF.div (oneF.sub h) hp).2⟩

theorem ratioF (h : Hit false j F s) (hs : Fit (xI narrow j) s) :
    Fit (ratioI narrow j) (Real.exp F/Q s) := by
  have he : Real.log (Q s)+Real.log (K s)/Chart.m = F := h.level
  rw [← he,Real.exp_add,Real.exp_log h.pos,mul_div_cancel_left₀ _ h.pos.ne',
    ← Real.log_neg_eq_log (K s)]
  exact expF ((logF hs).div mF (by decide +kernel)) (by cases narrow <;> cases j <;> decide +kernel)

theorem smallFit (h : Hit false j F s) (hs : Real.exp F ≤ 1/10^7) : Fit (xI true j) s := by
  have hr := (ratioF (narrow := false) h h.outerFit).range 1 3 2 (by cases j <;> decide +kernel)
  push_cast at hr
  have hq : Q s ≤ 2/10^7 := by linarith only [(le_div_iff₀ h.pos).mp hr.1,hs]
  have he := abs_le.mp (h.outer_dist.trans hq)
  have hp := rootF.range 9589984 9589985 (10^7) (by decide +kernel)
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

theorem lead_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^7) :
    3364/1000 ≤ diff false (lead F) F ∧ diff false (lead F) F ≤ 3369/1000 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((leadF b (smallFit b hs)).sub
    (leadF a (smallFit a hs))).range 3364 3369 1000 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2]

theorem rate_small (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^7) :
    3364/1000 ≤ diff false (rate F) F ∧ diff false (rate F) F ≤ 3369/1000 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((rateF b (smallFit b hs)).sub
    (rateF a (smallFit a hs))).range 3364 3369 1000 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2]

theorem lead_large (hf : F ∈ band) :
    31/10 ≤ diff false (lead F) F ∧ diff false (lead F) F ≤ 38/10 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((leadF (narrow:=false) b b.outerFit).sub
    (leadF (narrow:=false) a a.outerFit)).range 31 38 10 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2]

theorem rate_large (hf : F ∈ band) :
    1/1 ≤ diff false (rate F) F ∧ diff false (rate F) F ≤ 6/1 := by
  have a := hit false false hf
  have b := hit false true hf
  have h := ((rateF (narrow:=false) b b.outerFit).sub
    (rateF (narrow:=false) a a.outerFit)).range 1 6 1 (by decide +kernel)
  push_cast at h
  unfold diff
  constructor <;> linarith only [h.1,h.2]

theorem narrow_w (hf : F ∈ band) (hs : Real.exp F ≤ 1/10^7) :
    -60213/10^5 ≤ X false (x false false F) ∧ X false (x false false F) ≤ -60212/10^5 ∧
      71404/10^6 ≤ X false (x false true F) ∧ X false (x false true F) ≤ 71407/10^6 := by
  have h := (XF false (smallFit (hit false false hf) hs)).range (-60213) (-60212) (10^5) (by decide +kernel)
  have k := (XF false (smallFit (hit false true hf) hs)).range 71404 71407 (10^6) (by decide +kernel)
  push_cast at h k
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.1,h.2,k.1,k.2]

end
end Ring77.OuterEnd

/-! # Bounds on the logarithms in the outer cut -/
namespace Ring77.OuterEnd
open Quartic77.Fixed Low77.Bounds Low77.Fractions.Bound
open Low77 (epX)
open Low77.Fractions (root root_sq root_dist Qpoly y4 l0 l1 l2 l3 sl sr)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F s : ℝ} {j : Bool}

def rest (s : ℝ) := y4*s + l2*Real.log (Q s) + l3*(Real.log (root+s)-Real.log (root-s)) +
  sl*Real.log (s-epX false) + sr*Real.log (epX true-s)

theorem cut_eq (s : ℝ) : cut s = (l0*s+l1)/Q s + rest s := by
  unfold cut Low77.Fractions.primitive Low77.Fractions.regular rest
  ring

private theorem logq (h : Hit false j F s) : |Real.log (Q s)| ≤ 1-F := by
  have he : Real.log (Q s)+Real.log (K s)/Chart.m = F := h.level
  have hl := ((logF (narrow := false) (j := j) h.outerFit).div mF (by decide +kernel)).range
    (-1) 1 1 (by cases j <;> decide +kernel)
  rw [Real.log_neg_eq_log] at hl
  push_cast at hl
  have hp : Q s < 6/1000 := h.edge.1
  rw [abs_of_nonpos (Real.log_nonpos h.pos.le (by linarith only [hp]))]
  linarith only [hl.2,he]

/-- The sum of the two logarithms is log Q. Each summand is bounded above. -/
private theorem logroot (h : Hit false j F s) : |Real.log (root+s)-Real.log (root-s)| ≤ 3-F := by
  obtain ⟨ha,hb⟩ := root_dist h.pos
  have he : Real.log (root+s)+Real.log (root-s) = Real.log (Q s) := by
    rw [← Real.log_mul ha.ne' hb.ne',Qpoly,← root_sq]
    congr 1
    ring
  have hr := rootF.range 0 1 1 (by decide +kernel)
  push_cast at hr
  have ⟨hx,hy⟩ := abs_lt.mp h.size
  have hl := (abs_le.mp (logq h)).1
  rw [abs_le]
  constructor <;> linarith only [he,hr.2,hx,hy,hl,Real.log_le_sub_one_of_pos ha,Real.log_le_sub_one_of_pos hb]

private theorem loggap (h : Hit false j F s) (i : Bool) : |Real.log (s-epX i)| ≤ 5 := by
  have he := (EF i).range (-94) 94 100 (by cases i <;> decide +kernel)
  push_cast at he
  have hp : |epX i| ≤ 94/100 := by rw [abs_le]; constructor <;> linarith only [he.1,he.2]
  have ha : 1/100 ≤ |s-epX i| := by
    linarith only [abs_sub_abs_le_abs_sub s (epX i),h.outer_size,hp]
  have hb : |s-epX i| ≤ 200/100 := by
    linarith only [abs_sub s (epX i),h.size,hp]
  have hd : Low77.LogOK 1 200 100 (-5) 1 1 := by decide +kernel
  have hr := hd.bounds (x := |s-epX i|) (by push_cast; exact ⟨ha,hb⟩)
  push_cast at hr
  rw [Real.log_abs] at hr
  rw [abs_le]
  constructor <;> linarith only [hr.1,hr.2]

private theorem product {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    -(u*v) ≤ a*b ∧ a*b ≤ u*v := by
  rw [← abs_le,abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem bound {v : _root_.Dyadic.Box} {t : ℝ} (h : Fit v t) (p : ℤ)
    (hk : 0 < (1:ℤ) ∧ -p*_root_.Dyadic.S ≤ v.lo*1 ∧ v.hi*1 ≤ p*_root_.Dyadic.S) : |t| ≤ p := by
  simpa only [Int.cast_neg,Int.cast_one,div_one,abs_le] using h.range (-p) p 1 hk

theorem rest_bound (h : Hit false j F s) : |rest s| ≤ 500-68*F := by
  have h₁ := product (bound y4F 2 (by decide +kernel)) h.size.le
  have h₂ := product (bound l2F 34 (by decide +kernel)) (logq h)
  have h₃ := product (bound l3F 34 (by decide +kernel)) (logroot h)
  have h₄ := product (bound slF 1 (by decide +kernel)) (loggap h false)
  have h₅ := product (bound srF 67 (by decide +kernel)) (loggap h true)
  push_cast at h₁ h₂ h₃ h₄ h₅
  rw [rest,show epX true-s = -(s-epX true) by ring,Real.log_neg_eq_log,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]

theorem rest_diff (hf : F ∈ band) : |diff false rest F| ≤ 1000-136*F := by
  have ⟨ha,hb⟩ := abs_le.mp (rest_bound (hit false true hf))
  have ⟨hc,hd⟩ := abs_le.mp (rest_bound (hit false false hf))
  rw [diff,abs_le]
  constructor <;> linarith only [ha,hb,hc,hd]


end
end Ring77.OuterEnd
