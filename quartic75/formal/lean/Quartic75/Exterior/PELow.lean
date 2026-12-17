import Quartic75.Exterior.PELowRule
import Quartic75.Exterior.PEPanel

namespace PeakEarly
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace Verify
variable {F x jf v : ℝ}

private lemma phase_eq (F x s : ℝ) : (lowC F x).phase s = LowPhase.phase x ((lowC F x).z s) := by
  simp [Curve.phase,lowC,Curve.z,Curve.m,Curve.rise,LowPhase.phase]

private lemma low_estimate (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F))
    (hmark : |LowPhase.phase x (Z F)-kAt F (Z F)| ≤ 1/10^100) :
    Estimate (lowC F x) (Dlo F) (1/10^54) := by
  have herr : (1:ℝ)/10^100 ≤ 1/10 := by norm_num
  have hg := LowPhase.near ht hx herr hmark
  intro s hs d hd j f hj hp
  obtain ⟨v,hp⟩ := hp
  let z := (lowC F x).z s
  have ht' : s^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg s,pow_le_one₀ hs.1 hs.2⟩
  have hm : z ∈ Icc x (Z F) := by
    change x+(Z F-x)*s^2 ∈ Icc x (Z F)
    exact Body.mix_mem (v:=fun _ => x) (w:=Z) hx.2 ht'
  have hz : |z-lowZ F s| ≤ 20*(1/10^100:ℝ) := by
    have hh : z-lowZ F s = (x-a F)*(1-s^2) := by
      unfold z lowZ lowC Curve.z Curve.gap
      dsimp
      ring
    rw [hh,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [ht'.1])).trans hg
  have hj' : |j-kAt F (lowZ F s)| ≤ 1/10^90 := by
    rw [phase_eq] at hj
    change |j-LowPhase.phase x z| ≤ tol at hj
    unfold tol at hj
    have hh := LowPhase.transfer ht hx herr hmark hm (Body.low_mem ht hs) hz
    linarith only [abs_sub_le j (LowPhase.phase x z) (kAt F (lowZ F s)),hj,hh]
  have hab : Cap75.PairBound (1/10^80) 1 (d*(Z F-x)) (d*(Z F-a F)) := by
    have aux (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ Z F) : |d*(Z F-t)| ≤ 1 := by
      have hu := sub_nonneg.mpr h₂
      rw [abs_of_nonneg (mul_nonneg hd.1 hu)]
      linarith only [mul_le_of_le_one_left hu hd.2,h₁,ht.zl]
    refine ⟨aux x (by linarith only [hx.1]) hx.2,aux _ ht.turns.pos.le ht.lower.le,?_⟩
    rw [show d*(Z F-x)-d*(Z F-a F) = d*(a F-x) by ring,abs_mul,abs_of_nonneg hd.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd.2).trans (hg.trans (by norm_num))
  exact LowPhase.point ht hs rfl (hz.trans (by norm_num)) hj' hab hp

theorem Sum.low_error (p : Sum (lowC F x) jf v) (ht : Good F) (hx : x ∈ Icc (1/10:ℝ) (Z F))
    (he : |jf-(-K (l F))| ≤ tol) : |v-low F| ≤ 1/10^49 := by
  have ho : (lowC F x).ordered := ⟨(by linarith only [hx.1] : (1:ℝ)/20 ≤ x),hx.2⟩
  have hmark : |LowPhase.phase x (Z F)-kAt F (Z F)| ≤ 1/10^100 := by
    have hp := p.marker ho
    have hw : (lowC F x).z 1 = Z F := by simp [Curve.z,Curve.gap,lowC]
    rw [phase_eq,hw,abs_sub_comm] at hp
    rw [←ht.kAt_Z] at he
    unfold tol at he hp
    linarith only [hp,he,abs_sub_le (LowPhase.phase x (Z F)) jf (kAt F (Z F))]
  have hc : ContinuousOn (Dlo F) (Icc (0:ℝ) 1) := by
    intro s hs
    have h : ContinuousAt (lowZ F) s := by unfold lowZ;fun_prop
    have hu := Peak75.Nominal.uD_cont F (ht.turns.pos.trans_le (Body.low_mem ht hs).1)
    exact ((continuousAt_const.mul continuousAt_id).mul (hu.comp h)).continuousWithinAt
  exact (p.error ho hc (low_estimate ht hx hmark) (by norm_num)).trans (by norm_num)

end Verify

end
end PeakEarly
