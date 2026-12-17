import Quartic77.Full.FOValues
import Quartic77.Full.FOApprox
import Quartic77.Full.FOPi
import Quartic75.Center.WCPackedBase

/-! Compare the panel integrals with the degree-twenty product.
The two sums of absolute coefficients split at exponent twenty. -/
namespace Full77.Rescale
open MidChord.Poly (P ev plus scale wt diff ev_plus ev_scale ev_der)
open Quartic77.Tangency (pNum pDen ordinary)
set_option autoImplicit false
set_option exponentiation.threshold 600
set_option maxRecDepth 60000

def even : P → P
  | [] => []
  | c::p => c :: 0 :: even p
def oddPoly (p : P) := 0 :: even p
def stretch : P → P
  | [] => []
  | c::p => c :: scale 21 (stretch p)

def aPi : ℤ := 3141592653589793238462643383279
def bPi : ℤ := 10^30
def ns : ℤ := 1927451932986928812524068515392928
def ds : ℤ := 10^26
def bits : ℤ := 2^2240
def den : ℤ := bPi*bits*ds*pDen
def factor : ℤ := 10^320*ds*pDen
def minor := scale factor (oddPoly vCoeffs)
def major := plus (plus (scale (bPi*factor) (even pCoeffs)) (scale aPi minor))
  (scale (-(bits*bPi*ns)) (stretch pNum))

def Fits (p v : P) : Prop :=
  10^11*(wt (p.take 20)+wt (v.take 20)) ≤ den ∧
  10^7*(wt (p.drop 20)+wt (v.drop 20)) ≤ 8*den
  deriving Decidable

theorem value_ok : Fits major minor := by decide +kernel
theorem slope_ok : Fits (diff major) (diff minor) := by decide +kernel

noncomputable section
def del := Real.pi*(bPi:ℝ)-(aPi:ℝ)
def err (p v : P) (x : ℝ) := (ev p x + del*ev v x)/(den:ℝ)
def model (x : ℝ) := (ev pCoeffs (x^2)+Real.pi*x*ev vCoeffs (x^2))/(bits:ℝ)/size

theorem den_pos : (0:ℝ) < den := by unfold den bPi bits ds pDen; positivity

private theorem del_abs : |del| ≤ 1 := by
  simp only [del,bPi,aPi,Int.cast_pow,Int.cast_ofNat,abs_le]
  constructor <;> linarith only [pi_lo,pi_hi]

theorem ev_even (p : P) (u : ℝ) : ev (even p) u = ev p (u^2) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [even,ev,ev,ev,ih,Int.cast_zero]; ring

theorem ev_odd (p : P) (u : ℝ) : ev (oddPoly p) u = u*ev p (u^2) := by
  rw [oddPoly,ev,ev_even,Int.cast_zero,zero_add]

theorem ev_stretch (p : P) (u : ℝ) :
    ev (stretch p) u = Quartic77.Tangency.IntPoly.eval p (21*u) := by
  induction p with
  | nil => rfl
  | cons c p ih => rw [stretch,ev,ev_scale,ih,Quartic77.Tangency.IntPoly.eval,Int.cast_ofNat]; ring

theorem model_eq : model = fun x => ordinary weight x + err major minor x := by
  funext x
  have he : weight = (ns:ℝ)/ds := by simp only [weight,ns,ds,Int.cast_pow,Int.cast_ofNat]
  have hp : (pDen:ℝ) ≠ 0 := by unfold pDen; positivity
  have hb : (bits:ℝ) ≠ 0 := by unfold bits; positivity
  have hc : (bPi:ℝ) ≠ 0 := by unfold bPi; positivity
  have hd : (ds:ℝ) ≠ 0 := by unfold ds; positivity
  simp only [model,he,ordinary,Quartic77.Tangency.period,err,major,minor,den,factor,
    size,del,ev_plus,ev_scale,ev_stretch,ev_even,ev_odd,
    Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  field_simp
  ring

variable {x : ℝ} {p v : P}

theorem split_at (p : P) (n : ℕ) (x : ℝ) :
    ev p x = ev (p.take n) x + x^n*ev (p.drop n) x := by
  induction n generalizing p with
  | zero => simp [ev]
  | succ n ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      rw [List.take_succ_cons,List.drop_succ_cons,ev,ev,ih p,pow_succ]
      ring

private theorem bound (a : P) (hx : |x| ≤ 1) :
    |ev a x| ≤ wt (a.take 20) + x^20*(wt (a.drop 20):ℝ) := by
  have hh : 0 ≤ x^20 := by positivity
  rw [split_at a 20 x]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg hh]
  exact add_le_add (MidChord.Poly.bound _ hx) (mul_le_mul_of_nonneg_left (MidChord.Poly.bound _ hx) hh)

theorem Fits.error (h : Fits p v) (hx : |x| ≤ 1) :
    |err p v x| ≤ 1/10^11+8/10^7*x^20 := by
  have hh : 0 ≤ x^20 := by positivity
  have ha : (10:ℝ)^11*((wt (p.take 20):ℝ)+(wt (v.take 20):ℝ)) ≤ den := by exact_mod_cast h.1
  have hb : (10:ℝ)^7*((wt (p.drop 20):ℝ)+(wt (v.drop 20):ℝ)) ≤ 8*(den:ℝ) := by exact_mod_cast h.2
  have hc : |del*ev v x| ≤ |ev v x| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) del_abs
  rw [err,abs_div,abs_of_pos den_pos,div_le_iff₀ den_pos]
  linarith only [abs_add_le (ev p x) (del*ev v x), bound p hx, bound v hx, hc, ha,
    mul_le_mul_of_nonneg_left hb hh]

theorem err_has (p v : P) (u : ℝ) :
    HasDerivAt (err p v) (err (diff p) (diff v) u) u :=
  ((ev_der p u).add ((ev_der v u).const_mul del)).div_const _

theorem model_gap (hx : x ∈ interval) :
    CertReal.Close (1/10^11+8/10^7*x^20) model (ordinary weight) x := by
  have h : |x| ≤ 1 := abs_le.mpr ⟨by linarith only [hx.1],hx.2⟩
  rw [model_eq]
  constructor
  · simpa only [add_sub_cancel_left] using value_ok.error h
  · have hd : DifferentiableAt ℝ (ordinary weight) x :=
      Quartic77.Tangency.period_diff _ _ _ _
    have ht := hd.hasDerivAt.add (err_has major minor x)
    change HasDerivAt (fun x => ordinary weight x + err major minor x) _ _ at ht
    rw [ht.deriv,add_sub_cancel_left]
    exact slope_ok.error h

end
end Full77.Rescale
