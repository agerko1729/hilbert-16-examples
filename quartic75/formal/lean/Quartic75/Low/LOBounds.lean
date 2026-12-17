import Quartic75.Low.LOMidConsts
import Quartic75.Low.LOArctan

/-! # Integral bounds on the reference ellipse -/
namespace LowChord.Mid
noncomputable section
set_option autoImplicit false
namespace Prim
local notation "kl" => (211375509/10^7:ℝ)
local notation "ku" => (211375512/10^7:ℝ)

def low (s : ℝ) :=
  (27755327/100)*s/(1+(ku*s)^2) + (19343426/1000)*(appr (kl*s)-1/10^6) + (71806/100)*s
def high (s : ℝ) :=
  (27755328/100)*s/(1+(kl*s)^2) + (19343428/1000)*(appr (ku*s)+1/10^6) + (71807/100)*s

private theorem test {s L U : ℝ} (hs : 0 ≤ s)
    (ha : 1/2 ≤ kl*s) (hb : ku*s ≤ 2 ∨ 3 ≤ kl*s)
    (hp : 0 ≤ appr (kl*s)-1/10^6) (hl : L ≤ low s) (hu : high s ≤ U) :
    L ≤ V s ∧ V s ≤ U := by
  have hw := Box.point hs
  have ht := scale_bound.mul hw
  have hk := ht.lower.trans ht.upper
  have h1 := approx ha (hb.imp_left hk.trans)
  have h2 := approx (ha.trans hk) (hb.imp_right fun h => h.trans hk)
  have hd := (Box.point (show (0:ℝ) ≤ 1 by norm_num)).add ht.sq
  have h3 : Box (Real.arctan (scale*s)) (appr (kl*s)-1/10^6) (appr (ku*s)+1/10^6) :=
    ⟨hp,by linarith only [(abs_le.mp h1).1,Real.arctan_mono ht.lower],
      by linarith only [(abs_le.mp h2).2,Real.arctan_mono ht.upper]⟩
  have he : Box (V s) (low s) (high s) :=
    ((((a_bound.mul hw).div hd (by positivity)).add (b_bound.mul h3)).add (c_bound.mul hw))
  exact ⟨hl.trans he.lower,he.upper.trans hu⟩

private lemma h0 : V 0 = 0 := by simp [V]

private lemma v0 : 2649541/100 ≤ V (89995/10^6) ∧ V (89995/10^6) ≤ 2649548/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v1 : 2951656/100 ≤ V (282450/10^6) ∧ V (282450/10^6) ≤ 2951663/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v2 : 2649679/100 ≤ V (9002/10^5) ∧ V (9002/10^5) ≤ 2649685/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v3 : 2952383/100 ≤ V (284/1000) ∧ V (284/1000) ≤ 2952390/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v4 : 1762043/100 ≤ V (32/1000) ∧ V (32/1000) ≤ 1762049/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v5 : 2034079/100 ≤ V (41/1000) ∧ V (41/1000) ≤ 2034086/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v6 : 2632365/100 ≤ V (87/1000) ∧ V (87/1000) ≤ 2632372/100 := by
  apply test <;> norm_num [low,high,appr,poly]

private lemma v7 : 2645532/100 ≤ V (89275/10^6) ∧ V (89275/10^6) ≤ 2645538/100 := by
  apply test <;> norm_num [low,high,appr,poly]

end Prim

theorem jL₀ : 55900 ≤ jL 0 := by
  rw [jL,J_eq,Prim.h0]
  linarith only [Prim.v0.1,Prim.v1.1]

theorem jU₀ : jU 0 ≤ 56200 := by
  rw [jU,J_eq,Prim.h0]
  linarith only [Prim.v2.2,Prim.v3.2]

theorem jL32 : 20000 ≤ jL (32/1000) := by
  rw [jL,J_eq]
  linarith only [Prim.v0.1,Prim.v1.1,Prim.v4.2]

theorem jU41 : jU (41/1000) ≤ 15400 := by
  rw [jU,J_eq]
  linarith only [Prim.v2.2,Prim.v3.2,Prim.v5.1]

theorem jU87 : jU (87/1000) ≤ 3400 := by
  rw [jU,J_eq]
  linarith only [Prim.v2.2,Prim.v3.2,Prim.v6.1]

theorem jL89275 : 3101 ≤ jL (89275/10^6) := by
  rw [jL,J_eq]
  linarith only [Prim.v0.1,Prim.v1.1,Prim.v7.2]

#print axioms jL89275
end
end LowChord.Mid
