import Quartic75.Full.FORealPanel
import Quartic75.Medium.MCPoly
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integer comparison of the two period polynomials with the Chebyshev polynomial

Use a fixed positive rational scale. Its approximation to any other
normalization is unnecessary because the comparisons are directly against T₁₆.
All four tests are coefficient one-norms. The final two absorb the
uncertainty in the twentieth decimal place of π.
-/
namespace Full75.Rescale
open Quartic75 Set
open MidChord.Poly (P plus scale wt diff ev ev_plus ev_scale ev_der)
set_option autoImplicit false

def n : ℤ := 126784522995381920002054
def m : ℤ := 10^367
def aPi : ℤ := 314159265358979323846
def bPi : ℤ := 10^20

def even : P → P
  | [] => []
  | c::p => c::0::even p

def oddPoly (p : P) := 0 :: even p

def target : P :=
  [1,-512,43520,-1462272,25798656,-275185664,1926299648,-9313976320,32133218304,
    -80648077312,148562247680,-200655503360,196293427200,-135291469824,62277025792,
    -17179869184,2147483648]

def den (d : ℤ) := bPi*d*n
def minor (v : P) := scale m (oddPoly v)
def major (p v : P) (d : ℤ) :=
  plus (plus (scale (m*bPi) (even p)) (scale aPi (minor v))) (scale (den d) target)

def OK (p v : P) (d : ℤ) : Prop :=
  0 < d ∧ 5000000*wt (major p v d) ≤ den d ∧ 5000000*wt (diff (major p v d)) ≤ den d ∧
    5000000*wt (minor v) ≤ den d ∧ 5000000*wt (diff (minor v)) ≤ den d
  deriving Decidable

noncomputable section
def size : ℝ := (n:ℝ)/m
def del := Real.pi*(bPi:ℝ)-(aPi:ℝ)
def err (p v : P) (d : ℤ) (u : ℝ) := (ev p u+del*ev v u)/(den d:ℝ)
def raw (p v : P) (d : ℤ) (u : ℝ) := (ev p (u^2)+Real.pi*u*ev v (u^2))/(d:ℝ)
def shift (z : ℝ) := (z+1)/2
def model (p v : P) (d : ℤ) (z : ℝ) := -raw p v d (shift z)/size

theorem size_lower : 1/10^344 < size := by
  simp only [size,n,m,Int.cast_ofNat,Int.cast_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,show 367 = 23+344 by rfl,pow_add]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
theorem size_pos : 0 < size := lt_trans (by positivity) size_lower

private theorem del_abs : |del| ≤ 1 := by
  simp only [del,bPi,aPi,Int.cast_pow,Int.cast_ofNat,abs_le]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

theorem shift_has (z : ℝ) : HasDerivAt shift (1/2) z :=
  ((hasDerivAt_id' z).add_const 1).div_const 2

theorem shift_range {z : ℝ} (hz : |z| ≤ 999/1000) : 1/2000 ≤ shift z ∧ shift z ≤ 1 := by
  unfold shift
  constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem ev_even (p : P) (u : ℝ) : ev (even p) u = ev p (u^2) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [even,ev,ev,ev,ih,Int.cast_zero]; ring

theorem ev_odd (p : P) (u : ℝ) : ev (oddPoly p) u = u*ev p (u^2) := by
  rw [oddPoly,ev,ev_even,Int.cast_zero,zero_add]

theorem ev_target (u : ℝ) : ev target u = Cheb.T16 (2*u-1) := by
  simp only [target,ev,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Cheb.T16,Cheb.double]
  ring

variable {d : ℤ} {u z : ℝ} {p v : P}

theorem model_eq (hd : 0 < d) : model p v d =
    fun z => Cheb.T16 z - err (major p v d) (minor v) d (shift z) := by
  funext z
  have he : 2*shift z-1 = z := by unfold shift; ring
  simp only [model,raw,err,major,minor,ev_plus,ev_scale,ev_even,ev_odd,ev_target,he,den,del,size,Int.cast_mul]
  have hn : (n:ℝ) ≠ 0 := by unfold n; positivity
  have hm : (m:ℝ) ≠ 0 := by unfold m; positivity
  have hb : (bPi:ℝ) ≠ 0 := by unfold bPi; positivity
  have hp : (d:ℝ) ≠ 0 := (Int.cast_pos.mpr hd).ne'
  field_simp
  ring

theorem err_has (p v : P) (d : ℤ) (u : ℝ) :
    HasDerivAt (err p v d) (err (diff p) (diff v) d u) u :=
  ((ev_der p u).add ((ev_der v u).const_mul del)).div_const _

private theorem estimate (hd : 0 < d) (hp : 5000000*wt p ≤ den d) (hv : 5000000*wt v ≤ den d)
    (hu : |u| ≤ 1) : |err p v d u| ≤ 1/2500000 := by
  have he : (0:ℝ) < den d := Int.cast_pos.mpr (by unfold den n bPi; positivity)
  have hp' : (5000000:ℝ)*wt p ≤ den d := by exact_mod_cast hp
  have hv' : (5000000:ℝ)*wt v ≤ den d := by exact_mod_cast hv
  have hb : |del*ev v u| ≤ |ev v u| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) del_abs
  rw [err,abs_div,abs_of_pos he,div_le_iff₀ he]
  linarith only [abs_add_le (ev p u) (del*ev v u),MidChord.Poly.bound p hu,MidChord.Poly.bound v hu,hp',hv',hb]

theorem model_diff (hd : 0 < d) (z : ℝ) : DifferentiableAt ℝ (model p v d) z := by
  rw [model_eq hd]
  exact (Cheb.T16_deriv z).differentiableAt.sub
    ((err_has _ _ _ _).comp z (shift_has z)).differentiableAt

theorem OK.close (h : OK p v d) (hz : |z| ≤ 999/1000) :
    CertReal.Close (1/2500000) (model p v d) Cheb.T16 z := by
  have hu : |shift z| ≤ 1 := by
    rw [abs_of_nonneg (le_trans (by norm_num) (shift_range hz).1)]
    exact (shift_range hz).2
  obtain ⟨hd,ha,hb,hc,he⟩ := h
  have hv := estimate hd ha hc hu
  have hr := estimate hd hb he hu
  rw [model_eq hd]
  constructor
  · simpa only [sub_sub_cancel_left,abs_neg] using hv
  · have ht := (Cheb.T16_deriv z).differentiableAt.hasDerivAt
    have hs := (err_has (major p v d) (minor v) d (shift z)).comp z (shift_has z)
    have ha : HasDerivAt (fun z => Cheb.T16 z-err (major p v d) (minor v) d (shift z))
        (deriv Cheb.T16 z-err (diff (major p v d)) (diff (minor v)) d (shift z)*(1/2)) z := ht.sub hs
    rw [ha.deriv,sub_sub_cancel_left,abs_neg,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by norm_num)).trans hr

#print axioms OK.close
end
end Full75.Rescale
