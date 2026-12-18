import Quartic77.Full.FOInterp
import Quartic77.Full.FOPack

/-! # Bivariate dyadic proposals in local arc coordinate t and level w -/
namespace Full77.Level
open Function MidChord
set_option autoImplicit false

abbrev Rows := List Poly.P
abbrev S : ℤ := Pack.unit 2240
theorem Sp : (0:ℝ) < S := Int.cast_pos.mpr (Pack.unit_pos _)

def dx (p : Rows) : Rows := p.map Poly.diff
def idx (n : ℤ) : Rows → Rows
  | [] => []
  | c::p => Poly.scale n c :: idx (n+1) p

def dy (p : Rows) : Rows := idx 1 p.tail

def wt : Rows → ℤ
  | [] => 0
  | c::p => Poly.wt c + 10^28*wt p

def atT (p : Rows) (t : ℤ) : Poly.P := p.map (fun q => Poly.atZ q t)

noncomputable section

def eval : Rows → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c::p, t, w => Poly.ev c t + w*eval p t w

def val (p : Rows) (t w : ℝ) := eval p t w/(S:ℝ)

private theorem row_smooth (p : Poly.P) : ContDiff ℝ 2 (Poly.ev p) := by
  induction p with
  | nil => exact contDiff_const
  | cons c p ih => exact contDiff_const.add (contDiff_id.mul ih)

theorem eval_smooth (p : Rows) : ContDiff ℝ 2 (uncurry (eval p)) := by
  induction p with
  | nil => exact contDiff_const
  | cons c p ih => exact ((row_smooth c).comp contDiff_fst).add (contDiff_snd.mul ih)

theorem smooth (p : Rows) : ContDiff ℝ 2 (uncurry (val p)) := (eval_smooth p).div_const _

theorem eval_dx (p : Rows) (t w : ℝ) :
    HasDerivAt (fun j => eval p j w) (eval (dx p) t w) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons c p ih => exact (Poly.ev_der c t).add (ih.const_mul w)

private theorem eval_idx (p : Rows) (t w : ℝ) (n : ℤ) :
    eval (idx n p) t w = n*eval p t w+w*eval (dy p) t w := by
  induction p generalizing n with
  | nil => simp [idx,dy,eval]
  | cons c p ih =>
    change eval (idx n (c::p)) t w = n*eval (c::p) t w+w*eval (idx 1 p) t w
    rw [idx,eval,eval,Poly.ev_scale,ih (n+1),ih 1,Int.cast_add,Int.cast_one]
    ring

theorem eval_dy (p : Rows) (t w : ℝ) :
    HasDerivAt (eval p t) (eval (dy p) t w) w := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons c p ih =>
    change HasDerivAt (fun x => Poly.ev c t+x*eval p t x) (eval (idx 1 p) t w) w
    rw [eval_idx,Int.cast_one]
    exact ((hasDerivAt_id' w).mul ih).const_add _

theorem val_dx (p : Rows) (t w : ℝ) : HasDerivAt (fun x => val p x w) (val (dx p) t w) t :=
  (eval_dx p t w).div_const _

theorem val_dy (p : Rows) (t w : ℝ) : HasDerivAt (val p t) (val (dy p) t w) w :=
  (eval_dy p t w).div_const _

theorem d1_val (p : Rows) : d1 (val p) = val (dx p) :=
  funext fun t => funext fun w => (val_dx p t w).deriv

theorem d2_val (p : Rows) : d2 (val p) = val (dy p) :=
  funext fun t => funext fun w => (val_dy p t w).deriv

theorem eval_at (p : Rows) (t : ℤ) (w : ℝ) : eval p t w = Poly.ev (atT p t) w := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    change Poly.ev c t + w*eval p t w = ↑(Poly.atZ c t) + w*Poly.ev (atT p t) w
    rw [Poly.atZ_ev,ih]

theorem val_at (p : Rows) (t : ℤ) (w : ℝ) : val p t w = Poly.ev (atT p t) w/(S:ℝ) := by
  rw [val,eval_at]

theorem major (p : Rows) {t : ℝ} (ht : |t| ≤ 1) : Major (val p t) ((wt p:ℝ)/S) := by
  induction p with
  | nil =>
    change Major (fun _ => 0/(S:ℝ)) ((0:ℤ)/(S:ℝ))
    simp only [Int.cast_zero,zero_div]
    exact Major.const (by norm_num)
  | cons c p ih =>
    rw [show val (c::p) t = (fun w => Poly.ev c t/S+w*val p t w) by
      funext w; unfold val; rw [eval]; ring]
    apply Major.horner ih
    rw [abs_div,abs_of_pos Sp,wt,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,R]
    rw [add_div,mul_div_assoc]
    exact add_le_add_left (div_le_div_of_nonneg_right (Poly.bound c ht) Sp.le) _

theorem major_of (p : Rows) {t C : ℝ} (ht : |t| ≤ 1) (hc : (wt p:ℝ) ≤ C*S) :
    Major (val p t) C :=
  (major p ht).mono ((div_le_iff₀ Sp).mpr hc)

#print axioms major
#print axioms d1_val
#print axioms d2_val
end
end Full77.Level
