import Quartic77.Full.FOTable
import Quartic77.Full.FORealPanel

/-! # Endpoint values and the height derivatives at panel joins -/
namespace Full77.Ends
open MidChord.Poly (P plus scale wt diff ev ev_der ev_plus ev_scale)
open Level (Rows atT S Sp)
set_option autoImplicit false

structure Summary where
  lm : P
  lp : P
  am : P
  ap : P
  moment : P

def sub (u v : P) := plus u (scale (-1) v)
def integral (p : Rows) := sub (atT p 1) (atT p (-1))

structure Checked (s : Summary) (T : Table.Box) : Prop where
  lm : atT T.L (-1) = s.lm
  lp : atT T.L 1 = s.lp
  am : atT T.A (-1) = s.am
  ap : atT T.A 1 = s.ap
  moment : integral T.F = s.moment

def Small (p : P) : Prop := wt p*10^560 ≤ S ∧ wt (diff p)*10^560 ≤ S
  deriving Decidable

def Join (s t : Summary) := Small (sub s.lp t.lm) ∧ Small (sub s.ap t.am)
  deriving Decidable

noncomputable section
def eval (p : P) (w : ℝ) := ev p w/(S:ℝ)
variable {w : ℝ} {p q : P}

theorem eval_has (p : P) (w : ℝ) : HasDerivAt (eval p) (eval (diff p) w) w :=
  (ev_der p w).div_const _

theorem eval_sub (p q : P) (w : ℝ) : eval (sub p q) w = eval p w-eval q w := by
  simp only [eval,sub,ev_plus,ev_scale,Int.cast_neg,Int.cast_one,neg_one_mul]
  ring

theorem eval_add (p q : P) (w : ℝ) : eval (plus p q) w = eval p w+eval q w := by
  simp only [eval,ev_plus,add_div]

theorem eval_dyadic (p : P) (w : ℝ) : eval p w = ev p w/(2^2240:ℝ) := by
  simp only [eval,Level.S,Pack.unit,Int.cast_pow,Int.cast_ofNat]

theorem eval_left (p : Rows) : Level.val p (-1) = eval (atT p (-1)) := by
  funext w
  simpa only [Int.cast_neg,Int.cast_one,eval] using Level.val_at p (-1) w

theorem eval_right (p : Rows) : Level.val p 1 = eval (atT p 1) := by
  funext w
  simpa only [Int.cast_one,eval] using Level.val_at p 1 w

theorem eval_zero (p : Rows) : Level.val p 0 = eval (atT p 0) := by
  funext w
  simpa only [Int.cast_zero,eval] using Level.val_at p 0 w

private theorem bound (hp : wt p*10^560 ≤ S) (hw : w ∈ CertReal.dom) : |eval p w| ≤ CertReal.tol := by
  have hu : |w| ≤ 1 := abs_le.mpr ⟨by linarith only [hw.1],hw.2⟩
  have he : (wt p:ℝ)*10^560 ≤ S := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using (Int.cast_le (R:=ℝ)).mpr hp
  rw [eval,abs_div,abs_of_pos Sp,CertReal.tol,div_le_div_iff₀ Sp (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (MidChord.Poly.bound p hu) (by positivity)).trans he

theorem Small.size (hp : Small p) (hw : w ∈ CertReal.dom) : CertReal.Size CertReal.tol (eval p) w := by
  refine ⟨bound hp.1 hw,?_⟩
  rw [(eval_has p w).deriv]
  exact bound hp.2 hw

theorem Small.close (hp : Small (sub p q)) (hw : w ∈ CertReal.dom) :
    CertReal.Close CertReal.tol (eval p) (eval q) w := by
  obtain ⟨ha,hb⟩ := hp.size hw
  rw [eval_sub] at ha
  rw [show eval (sub p q) = eval p-eval q from funext (eval_sub p q),
    deriv_sub (eval_has p w).differentiableAt (eval_has q w).differentiableAt] at hb
  exact ⟨ha,hb⟩

variable {s t : Summary} {T V : Table.Box}

theorem Checked.score (a : Checked s T) (w : ℝ) :
    (CertReal.Tree.leaf T.real).score w = eval s.moment w := by
  change Level.val T.F 1 w-Level.val T.F (-1) w = _
  rw [eval_right,eval_left,← eval_sub,← a.moment]
  rfl

theorem Checked.join (a : Checked s T) (b : Checked t V) (h : T.hi = V.lo) (hv : Join s t) :
    CertReal.Join T.real V.real := by
  constructor
  · change (T.hi:ℝ)/128 = (V.lo:ℝ)/128
    rw [h]
  · change ∀ w ∈ CertReal.dom, CertReal.Close CertReal.tol (Level.val T.L 1) (Level.val V.L (-1)) w
    rw [eval_right,eval_left,a.lp,b.lm]
    exact fun _ hw => hv.1.close hw
  · change ∀ w ∈ CertReal.dom, CertReal.Close CertReal.tol (Level.val T.A 1) (Level.val V.A (-1)) w
    rw [eval_right,eval_left,a.ap,b.am]
    exact fun _ hw => hv.2.close hw

theorem Checked.closure (a : Checked s T) (b : Checked t V) (hv : Small (plus s.am t.ap)) :
    ∀ w ∈ CertReal.dom, CertReal.Size CertReal.tol (fun v => T.real.A (-1) v+V.real.A 1 v) w := by
  have he : (fun v => T.real.A (-1) v+V.real.A 1 v) = eval (plus s.am t.ap) := by
    change (fun v => Level.val T.A (-1) v+Level.val V.A 1 v) = _
    rw [eval_left,eval_right,a.am,b.ap]
    exact (funext (eval_add _ _)).symm
  rw [he]
  exact fun _ hw => hv.size hw

#print axioms Checked.join
#print axioms Checked.score
#print axioms Checked.closure
end
end Full77.Ends
