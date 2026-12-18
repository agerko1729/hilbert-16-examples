import Quartic77.Exterior.Wall
import Quartic75.Tangency.DYOps

/- Adapted from Quartic75.Low.LOEndBase and LOEndBox. -/

/-! # Integer arithmetic for bounded real expressions on the wall -/
namespace Low77.Bounds
open Quartic77.Fixed _root_.Dyadic
set_option autoImplicit false

def Fit (a : Box) (x : ℝ) := Within a x
def numI (n : ℤ) : Box := ⟨S*n,S*n⟩
def intI (l r n : ℤ) := Box.div ⟨S*l,S*r⟩ n

def subI (a b : Box) := a.add b.neg
def divI (a b : Box) := a.mul b.inv
def sqI (a : Box) := a.mul a
def powI (a : Box) : ℕ → Box
  | 0 => numI 1
  | i+1 => (powI a i).mul a

variable {a b : Box} {x y : ℝ}

theorem numF (n : ℤ) : Fit (numI n) n := by simp [Fit,Within,numI]
theorem oneF : Fit (numI 1) 1 := by simpa only [Int.cast_one] using numF 1
theorem twoF : Fit (numI 2) 2 := by simpa only [Int.cast_ofNat] using numF 2
theorem threeF : Fit (numI 3) 3 := by simpa only [Int.cast_ofNat] using numF 3
theorem fiveF : Fit (numI 5) 5 := by simpa only [Int.cast_ofNat] using numF 5

theorem intF (l r n : ℤ) (hn : 0 < n) (h : (l:ℝ)/n ≤ x ∧ x ≤ (r:ℝ)/n) :
    Fit (intI l r n) x := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr hn
  have hh : Within ⟨S*l,S*r⟩ (x*(n:ℝ)) := by
    simp only [Within,Int.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h.1) S_pos.le,
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp h.2) S_pos.le⟩
  have hv := div_within hh hn
  rwa [mul_div_cancel_right₀ _ hp.ne'] at hv

namespace Fit
theorem add (h : Fit a x) (k : Fit b y) : Fit (a.add b) (x+y) := by
  simp only [Fit,Within,Box.add,Int.cast_add,_root_.mul_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
theorem neg (h : Fit a x) : Fit a.neg (-x) := by
  simp only [Fit,Within,Box.neg,Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem sub (h : Fit a x) (k : Fit b y) : Fit (subI a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg
theorem mul (h : Fit a x) (k : Fit b y) : Fit (a.mul b) (x*y) := mul_within h k
theorem sq (h : Fit a x) : Fit (sqI a) (x^2) := by rw [pow_two]; exact h.mul h
theorem pow (h : Fit a x) (n : ℕ) : Fit (powI a n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact oneF
  | succ n ih => rw [pow_succ]; exact ih.mul h
theorem div (h : Fit a x) (k : Fit b y) (hp : 0 < b.lo) : Fit (divI a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (inv_within k hp)
theorem sqrt (h : Fit a x) (b : Box) (hb : sqrtOK a b) : Fit b (Real.sqrt x) := sqrt_within h hb

theorem range (h : Fit a x) (l r n : ℤ)
    (hh : 0 < n ∧ l*S ≤ a.lo*n ∧ a.hi*n ≤ r*S) : (l:ℝ)/n ≤ x ∧ x ≤ (r:ℝ)/n := by
  have hp : (0:ℝ) < n := Int.cast_pos.mpr hh.1
  have hl : (l:ℝ)*S ≤ (a.lo:ℝ)*n := by exact_mod_cast hh.2.1
  have hr : (a.hi:ℝ)*n ≤ (r:ℝ)*S := by exact_mod_cast hh.2.2
  constructor
  · apply (div_le_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ S_pos
    linarith only [mul_le_mul_of_nonneg_right h.1 hp.le,hl]
  · apply (le_div_iff₀ hp).mpr
    apply le_of_mul_le_mul_right _ S_pos
    linarith only [mul_le_mul_of_nonneg_right h.2 hp.le,hr]

theorem mono (h : Fit a x) (b : Box) (hh : b.lo ≤ a.lo ∧ a.hi ≤ b.hi) : Fit b x :=
  ⟨(Int.cast_le.mpr hh.1).trans h.1,h.2.trans (Int.cast_le.mpr hh.2)⟩
end Fit
end Low77.Bounds

namespace Low77.Bounds
open Quartic77.Fixed _root_.Dyadic
set_option autoImplicit false

def pI := intI (1013216801589) (1013216801590) (10^12)
set_option maxRecDepth 65536 in
theorem pF : Fit pI (Data.p:ℝ) := by
  have hl : (1013216801589)/(10^12) ≤ Data.p := by decide +kernel
  have hr : Data.p ≤ (1013216801590)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def qI := intI (10491530294528) (10491530294529) (10^12)
set_option maxRecDepth 65536 in
theorem qF : Fit qI (Data.q:ℝ) := by
  have hl : (10491530294528)/(10^12) ≤ Data.q := by decide +kernel
  have hr : Data.q ≤ (10491530294529)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def dI := intI (283411314741) (283411314742) (10^12)
set_option maxRecDepth 65536 in
theorem dF : Fit dI (Data.d:ℝ) := by
  have hl : (283411314741)/(10^12) ≤ Data.d := by decide +kernel
  have hr : Data.d ≤ (283411314742)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def mI := intI (2789) (2789) (1)
set_option maxRecDepth 65536 in
theorem mF : Fit mI Chart.m := by
  unfold Chart.m
  have hl : (2789)/(1) ≤ Data.m := by decide +kernel
  have hr : Data.m ≤ (2789)/(1) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def cI := intI (936313505357) (936313505358) (10^12)
set_option maxRecDepth 65536 in
theorem cF : Fit cI (Data.c:ℝ) := by
  have hl : (936313505357)/(10^12) ≤ Data.c := by decide +kernel
  have hr : Data.c ≤ (936313505358)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def eI := intI (351165231316) (351165231317) (10^12)
set_option maxRecDepth 65536 in
theorem eF : Fit eI (Data.e:ℝ) := by
  have hl : (351165231316)/(10^12) ≤ Data.e := by decide +kernel
  have hr : Data.e ≤ (351165231317)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a0I := intI (464062869310) (464062869311) (10^12)
set_option maxRecDepth 65536 in
theorem a0F : Fit a0I (Data.a0:ℝ) := by
  have hl : (464062869310)/(10^12) ≤ Data.a0 := by decide +kernel
  have hr : Data.a0 ≤ (464062869311)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a1I := intI (4309230117613) (4309230117614) (10^12)
set_option maxRecDepth 65536 in
theorem a1F : Fit a1I (Data.a1:ℝ) := by
  have hl : (4309230117613)/(10^12) ≤ Data.a1 := by decide +kernel
  have hr : Data.a1 ≤ (4309230117614)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a2I := intI (1) (1) (1)
set_option maxRecDepth 65536 in
theorem a2F : Fit a2I (Data.a2:ℝ) := by
  have hl : (1)/(1) ≤ Data.a2 := by decide +kernel
  have hr : Data.a2 ≤ (1)/(1) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a3I := intI (11322764154) (11322764155) (10^12)
set_option maxRecDepth 65536 in
theorem a3F : Fit a3I (Data.a3:ℝ) := by
  have hl : (11322764154)/(10^12) ≤ Data.a3 := by decide +kernel
  have hr : Data.a3 ≤ (11322764155)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a4I := intI (-24959218689) (-24959218688) (10^12)
set_option maxRecDepth 65536 in
theorem a4F : Fit a4I (Data.a4:ℝ) := by
  have hl : (-24959218689)/(10^12) ≤ Data.a4 := by decide +kernel
  have hr : Data.a4 ≤ (-24959218688)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def a5I := intI (13752065242) (13752065243) (10^12)
set_option maxRecDepth 65536 in
theorem a5F : Fit a5I (Data.a5:ℝ) := by
  have hl : (13752065242)/(10^12) ≤ Data.a5 := by decide +kernel
  have hr : Data.a5 ≤ (13752065243)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def gI := intI (388096477709) (388096477710) (10^12)
set_option maxRecDepth 65536 in
theorem gF : Fit gI (Data.g:ℝ) := by
  have hl : (388096477709)/(10^12) ≤ Data.g := by decide +kernel
  have hr : Data.g ≤ (388096477710)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t0I := intI (-429384605049) (-429384605048) (10^12)
set_option maxRecDepth 65536 in
theorem t0F : Fit t0I (Data.t0:ℝ) := by
  have hl : (-429384605049)/(10^12) ≤ Data.t0 := le_trans (by decide +kernel) Quartic77.Concrete.t0_lower
  have hr : Data.t0 ≤ (-429384605048)/(10^12) := le_trans Quartic77.Concrete.t0_upper (by decide +kernel)
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t1I := intI (2092373270367) (2092373270368) (10^12)
set_option maxRecDepth 65536 in
theorem t1F : Fit t1I (Data.t1:ℝ) := by
  have hl : (2092373270367)/(10^12) ≤ Data.t1 := by decide +kernel
  have hr : Data.t1 ≤ (2092373270368)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t3I := intI (-1420383018376) (-1420383018375) (10^12)
set_option maxRecDepth 65536 in
theorem t3F : Fit t3I (Data.t3:ℝ) := by
  have hl : (-1420383018376)/(10^12) ≤ Data.t3 := by decide +kernel
  have hr : Data.t3 ≤ (-1420383018375)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def t5I := intI (-283957705141) (-283957705140) (10^12)
set_option maxRecDepth 65536 in
theorem t5F : Fit t5I (Data.t5:ℝ) := by
  have hl : (-283957705141)/(10^12) ≤ Data.t5 := by decide +kernel
  have hr : Data.t5 ≤ (-283957705140)/(10^12) := by decide +kernel
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr hl
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr hr
  apply intF _ _ _ (by norm_num)
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

def aI := (pI.mul (sqI cI)).add (qI.mul (sqI eI))
def bI := (((subI qI pI).mul cI).mul eI).mul dI
def k0I := subI (subI (numI 1) (pI.mul (sqI (eI.mul dI)))) (qI.mul (sqI (cI.mul dI)))
def QI (t : Box) := subI (subI (numI 1) (sqI dI)) (sqI t)
def KdI (t : Box) := (numI 2).mul (subI bI (aI.mul t))
def QdI (t : Box) := (numI 2).neg.mul t
def XI (i : Bool) (t : Box) := if i then (cI.mul t).add (eI.mul dI) else subI (eI.mul t) (cI.mul dI)
def EI (j : Bool) := if j then intI 932940742316 932940742317 (10^12)
  else intI (-123387309848) (-123387309847) (10^12)


theorem aF : Fit aI Quartic77.Fixed.Dyadic.Contact.a := (pF.mul cF.sq).add (qF.mul eF.sq)
theorem bF : Fit bI Quartic77.Fixed.Dyadic.Contact.b := (((qF.sub pF).mul cF).mul eF).mul dF
theorem k0F : Fit k0I (K 0) := by
  rw [show K 0 = 1-(Data.p:ℝ)*((Data.e:ℝ)*Data.d)^2-(Data.q:ℝ)*((Data.c:ℝ)*Data.d)^2 by
    unfold K Quartic77.Fixed.Dyadic.Contact.K Chart.K Aux.K Aux.U Aux.W; ring]
  exact (oneF.sub (pF.mul (eF.mul dF).sq)).sub (qF.mul (cF.mul dF).sq)

variable {z : Box} {s : ℝ}
theorem QF (h : Fit z s) : Fit (QI z) (Q s) := by
  rw [Q_eq]
  exact (oneF.sub dF.sq).sub h.sq
theorem KdF (h : Fit z s) : Fit (KdI z) (K' s) := twoF.mul (bF.sub (aF.mul h))
theorem QdF (h : Fit z s) : Fit (QdI z) (Q' s) := twoF.neg.mul h
theorem XF (i : Bool) (h : Fit z s) : Fit (XI i z) (X i s) := by
  cases i
  · rw [show X false s = (Data.e:ℝ)*s-(Data.c:ℝ)*Data.d by
      change _ * s + _ * _ = _; ring]
    exact (eF.mul h).sub (cF.mul dF)
  · rw [show X true s = (Data.c:ℝ)*s+(Data.e:ℝ)*Data.d by
      change _ * s - _ * _ = _; ring]
    exact (cF.mul h).add (eF.mul dF)

theorem EF (j : Bool) : Fit (EI j) (epX j) := by
  cases j
  · exact intF _ _ (10^12) (by norm_num) (by push_cast; constructor <;> linarith only [ep_left.1,ep_left.2])
  · exact intF _ _ (10^12) (by norm_num) (by push_cast; constructor <;> linarith only [ep_right.1,ep_right.2])

def stripI (j : Bool) := if j then intI 932940742315 932940742318 (10^12)
  else intI (-123387309849) (-123387309846) (10^12)

theorem stripF {j : Bool} {t : ℝ} (h : |t-epX j| ≤ 1/10^12) : Fit (stripI j) t := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  cases j
  · exact intF _ _ (10^12) (by norm_num) (by
      push_cast; constructor <;> linarith only [ep_left.1,ep_left.2,hl,hr])
  · exact intF _ _ (10^12) (by norm_num) (by
      push_cast; constructor <;> linarith only [ep_right.1,ep_right.2,hl,hr])
end Low77.Bounds
