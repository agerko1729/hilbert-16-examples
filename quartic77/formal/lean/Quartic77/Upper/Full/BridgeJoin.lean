import Quartic77.Upper.Full.Samples
import Quartic77.Upper.Full.Extend

namespace Full77.Upper
open CertReal Ends
open MidChord.Poly (wt ev)
open Level (S Sp)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 620
variable {w : ℝ} {p : MidChord.Poly.P}

lemma growth (hw : 1 ≤ w) (n : ℕ) (hn : p.length ≤ n+1) :
    |ev p w| ≤ (wt p:ℝ)*w^n := by
  induction p generalizing n with
  | nil => simp [ev,wt]
  | cons c p ih =>
    have hp : p.length ≤ n := by simpa only [List.length_cons,Nat.add_le_add_iff_right] using hn
    rw [ev,wt,Int.cast_add,Int.natCast_natAbs,Int.cast_abs]
    cases n with
    | zero =>
      have hz : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
      simp [hz,wt,ev]
    | succ n =>
      have he := ih n hp
      calc
        _ ≤ |(c:ℝ)|+w*|ev p w| := by
          have hh := abs_add_le (c:ℝ) (w*ev p w)
          rwa [abs_mul,abs_of_nonneg (zero_le_one.trans hw)] at hh
        _ ≤ |(c:ℝ)| * w^(n+1) + w*((wt p:ℝ)*w^n) :=
          add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hw))
            (mul_le_mul_of_nonneg_left he (zero_le_one.trans hw))
        _ = _ := by rw [pow_succ]; ring

lemma slack_eval (hw : w∈bridge) (h : Small p) (hp : p.length ≤ 22) : |eval p w| ≤ slack w := by
  have he : (wt p:ℝ)*10^560 ≤ S := by
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using (Int.cast_le (R:=ℝ)).mpr h.1
  have h₁ := growth hw.1 21 hp
  have hw₀ := zero_le_one.trans hw.1
  have hu : w^9 ≤ 10^90 := (pow_le_pow_left₀ hw₀ hw.2 9).trans_eq (by norm_num)
  have hz : |ev p w|/(S:ℝ) ≤ w^21/10^560 := by
    apply (div_le_div_iff₀ Sp (by positivity)).2
    linarith only [h₁,mul_le_mul_of_nonneg_right he (pow_nonneg hw₀ 21)]
  rw [eval,abs_div,abs_of_pos Sp]
  refine hz.trans ?_
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hw₀ 12),pow_nonneg hw₀ 12]

variable {s t : Summary} {T V : Table.Box}

def BridgeJoin (s t : Summary) : Prop :=
  Ends.Join s t ∧ (sub s.lp t.lm).length ≤ 22 ∧ (sub s.ap t.am).length ≤ 22
  deriving Decidable

theorem bridge_edge (hw : w ∈ bridge) (a : Ends.Checked s T) (b : Ends.Checked t V)
    (h : T.hi = V.lo) (hv : BridgeJoin s t) : Edge w (slack w) T.real V.real := by
  refine ⟨(a.join b h hv.1).meet,?_,?_⟩
  · change |Level.val T.L 1 w - Level.val V.L (-1) w| ≤ _
    rw [eval_right,eval_left,a.lp,b.lm,←eval_sub]
    exact slack_eval hw hv.1.1 hv.2.1
  · change |Level.val T.A 1 w - Level.val V.A (-1) w| ≤ _
    rw [eval_right,eval_left,a.ap,b.am,←eval_sub]
    exact slack_eval hw hv.1.2 hv.2.2

theorem bridge_closure (hw : w∈bridge) : |Tab0.box.real.A (-1) w + Tab5.box.real.A 1 w| ≤ slack w := by
  change |Level.val Tab0.box.A (-1) w+Level.val Tab5.box.A 1 w| ≤ _
  rw [eval_left,eval_right,Tab0.checked.am,Tab5.checked.ap,←eval_add]
  exact slack_eval hw Tab.oddOK (by decide +kernel)

end
end Full77.Upper
