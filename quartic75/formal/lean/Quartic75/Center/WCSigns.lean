import Quartic75.Center.WCBracket
import Quartic75.Center.WCSum0
import Quartic75.Center.WCSum1
import Quartic75.Center.WCDensity

/-! # A signed bracket for the widest of the twelve short chords -/
namespace WideChord
open Check MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 1300

private theorem signed {a b v w i : ℤ}
    (ha : val a ∈ left) (hb : val b ∈ right)
    (hw : WSum 4 (val a) (val b) (val v))
    (har : ASum 8 (Q (val b)) (Q (val a)) (K (val b)) (K (val a)) (val w))
    (hi : |(i:ℝ)| = 1) (hnet : 2*S < i*(v+w)*10^100) :
    1/10^100 < (i:ℝ)*I (val b) := by
  have he := WideChord.bound ha hb hw har (by decide) (by decide)
  rw [← val_add] at he
  have he' : |(i:ℝ)*I (val b) - i*val (v+w)| ≤ 1/10^110 := by
    rw [← mul_sub, abs_mul,hi,one_mul]; exact he
  have hl : 2*(S:ℝ) < (i:ℝ)*((v+w:ℤ):ℝ)*10^100 := by exact_mod_cast hnet
  have hu : 2/10^100 < (i:ℝ)*val (v+w) := by
    rw [val,← mul_div_assoc,div_lt_div_iff₀ (by positivity) Sp]
    exact hl
  linarith only [(abs_le.mp he').1, hu]

private theorem b₀ : val b0 ∈ right := by norm_num [b0,val,S,right]
private theorem b₁ : val b1 ∈ right := by norm_num [b1,val,S,right]

def bracket : Bracket where
  lo := val b0
  hi := val b1
  mem_lo := b₀
  mem_hi := b₁
  ordered := by norm_num [val,b0,b1,S]
  width := by norm_num [val,b0,b1,S]
  pos := by
    have ha : val a0 ∈ left := by norm_num [a0,val,S,left]
    have ht := signed (i:=1) ha b₀ wallSum0 arcSum0 (by norm_num) net0
    simpa only [Int.cast_one, one_mul] using ht
  neg := by
    have ha : val a1 ∈ left := by norm_num [a1,val,S,left]
    have ht := signed (i:=-1) ha b₁ wallSum1 arcSum1 (by norm_num) net1
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul] at ht
    linarith only [ht]

#print axioms bracket
end
end WideChord
