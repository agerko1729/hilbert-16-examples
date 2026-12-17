import Quartic75.Medium.MCPoly

/-! # Uniform dyadic error bounds for operations on polynomials -/
namespace MidChord.Poly
open Set
set_option autoImplicit false

def S : ℤ := 2^1200
theorem S_pos : 0 < S := by unfold S; positivity
theorem Sp : (0:ℝ) < S := Int.cast_pos.mpr S_pos

/-- A univariate polynomial on [-1,1] and an absolute error,
    both in units of 1/S. -/
structure Model where
  p : P
  err : ℤ

namespace Model
def exactP (p : P) : Model := ⟨p,0⟩
def literal (v : ℤ) := exactP [v]
def unit (v : ℤ) := literal (v*S)
def half := literal (S/2)

instance : Add Model := ⟨fun a b => ⟨plus a.p b.p,a.err+b.err⟩⟩
instance : Neg Model := ⟨fun a => ⟨scale (-1) a.p,a.err⟩⟩
instance : Sub Model := ⟨fun a b => a+(-b)⟩

def drift (a b : Model) := a.err*(wt b.p+b.err) + b.err*wt a.p
instance : Mul Model := ⟨fun a b =>
  let pq := times a.p b.p
  ⟨down S pq, a.drift b / S + 1 + pq.length⟩⟩

def absSize (a : Model) := wt a.p + a.err
def atSize (a : Model) (z : ℤ) := (atZ a.p z).natAbs + a.err

noncomputable section
def val (x : ℤ) : ℝ := x / (S:ℝ)
def eval (p : P) (t : ℝ) := ev p t / (S:ℝ)
def Fits (t : ℝ) (a : Model) (v : ℝ) : Prop := |(S:ℝ)*v - ev a.p t| ≤ a.err

variable {t x y : ℝ} {a b : Model}

theorem eval_der (p : P) (u : ℝ) : HasDerivAt (eval p) (eval (diff p) u) u :=
  (ev_der p u).div_const _

theorem continuous (p : P) : Continuous (eval p) :=
  continuous_iff_continuousAt.mpr (fun u => (eval_der p u).continuousAt)

theorem exact_fits (p : P) : Fits t (exactP p) (eval p t) := by
  simp only [Fits,exactP,eval,mul_div_cancel₀ _ Sp.ne',sub_self,abs_zero,Int.cast_zero,le_refl]

theorem literal_fits (v : ℤ) : Fits t (literal v) (val v) := by
  simpa only [literal,eval,ev,mul_zero,add_zero,val] using exact_fits (t:=t) [v]

theorem unit_fits (v : ℤ) : Fits t (unit v) v := by
  simpa only [unit,val,Int.cast_mul,mul_div_cancel_right₀ _ Sp.ne'] using
    literal_fits (t:=t) (v*S)

theorem half_fits : Fits t half (1/2) := by
  have e : S/2 * 2 = S := by decide +kernel
  have e' : ((↑(S/2):ℝ)) * 2 = S := by exact_mod_cast e
  have he : val (S/2) = 1/2 := (div_eq_iff Sp.ne').mpr (by linarith)
  rw [← he]; exact literal_fits _

theorem Fits.size (ha : Fits t a x) (ht : |t| ≤ 1) : (S:ℝ)*|x| ≤ a.absSize := by
  rw [absSize,Int.cast_add]
  have hk := abs_sub_abs_le_abs_sub ((S:ℝ)*x) (ev a.p t)
  rw [abs_mul,abs_of_pos Sp] at hk
  unfold Fits at ha
  linarith only [hk,ha,bound a.p ht]

theorem Fits.sizeAt {z : ℤ} (ha : Fits z a x) : (S:ℝ)*|x| ≤ a.atSize z := by
  rw [atSize,Int.cast_add,Int.natCast_natAbs,Int.cast_abs,← atZ_ev]
  have hk := abs_sub_abs_le_abs_sub ((S:ℝ)*x) (ev a.p z)
  rw [abs_mul,abs_of_pos Sp] at hk
  unfold Fits at ha
  linarith only [hk,ha]

theorem Fits.add (ha : Fits t a x) (hb : Fits t b y) : Fits t (a+b) (x+y) := by
  change |(S:ℝ)*(x+y) - ev (plus a.p b.p) t| ≤ ↑(a.err+b.err)
  rw [Int.cast_add,ev_plus,mul_add,show (S:ℝ)*x +S*y - (ev a.p t+ev b.p t) =
    (S*x-ev a.p t) + (S*y-ev b.p t) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Fits.neg (ha : Fits t a x) : Fits t (-a) (-x) := by
  change |(S:ℝ)*(-x) - ev (scale (-1) a.p) t| ≤ a.err
  rw [ev_scale,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,neg_sub_neg,abs_sub_comm]
  exact ha

theorem Fits.sub (ha : Fits t a x) (hb : Fits t b y) : Fits t (a-b) (x-y) := by
  rw [sub_eq_add_neg x y]
  exact ha.add hb.neg

theorem Fits.mul (ha : Fits t a x) (hb : Fits t b y) (ht : |t| ≤ 1) :
    Fits t (a*b) (x*y) := by
  let pq := times a.p b.p
  have he : 0 ≤ (a.err:ℝ) := (abs_nonneg _).trans ha
  have he' : 0 ≤ (b.err:ℝ) := (abs_nonneg _).trans hb
  have q : |(S:ℝ)*y| ≤ ↑(wt b.p+b.err) := by
    rw [abs_mul,abs_of_pos Sp]
    exact hb.size ht
  have h1 : |((S:ℝ)*x - ev a.p t)*(S*y)| ≤ (a.err:ℝ)*↑(wt b.p+b.err) := by
    rw [abs_mul]; exact mul_le_mul ha q (abs_nonneg _) he
  have h2 : |((S:ℝ)*y - ev b.p t)*ev a.p t| ≤ (b.err:ℝ)*↑(wt a.p) := by
    rw [abs_mul]; exact mul_le_mul hb (bound a.p ht) (abs_nonneg _) he'
  have h : |(S:ℝ)*(x*y) - ev pq t / S| ≤ (a.drift b:ℝ)/S := by
    apply (le_div_iff₀ Sp).mpr
    rw [← abs_of_pos Sp,← abs_mul,abs_of_pos Sp,sub_mul,div_mul_cancel₀ _ Sp.ne']
    rw [show ev pq t = ev a.p t*ev b.p t from ev_times _ _ _,
      show (S:ℝ)*(x*y)*S-ev a.p t*ev b.p t =
        (S*x-ev a.p t)*(S*y)+(S*y-ev b.p t)*ev a.p t by ring]
    simp only [drift,Int.cast_add,Int.cast_mul] at h1 ⊢
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hl := (abs_le.mp (round_one (drift a b) S S_pos)).2
  have hk := round_poly S S_pos pq ht
  have hc := abs_sub_le ((S:ℝ)*(x*y)) (ev pq t / S) (ev (down S pq) t)
  change |(S:ℝ)*(x*y) - ev (down S pq) t| ≤ ↑(drift a b / S + 1 + (pq.length:ℤ))
  rw [Int.cast_add,Int.cast_add,Int.cast_one,Int.cast_natCast]
  linarith only [h,hl,hk,hc]

end
end Model
end MidChord.Poly
