import Quartic75.Low.LOWData

/-! # Explicit bounds for the positive implicit root -/

namespace LowChord.West
open Quartic75 Set MeasureTheory
noncomputable section
set_option autoImplicit false
set_option linter.style.longLine false
local notation "m" => Chart.m
local notation "p" => C false
local notation "δ" => d false
local notation "a₀" => a false
local notation "b₀" => b false
local notation "B₀" => B false
local notation "Z₀" => Z false
local notation "k₀" => k false
variable {s F : ℝ}

lemma zl (ht : Real.exp F ≤ 1/5) (s : ℝ) : Real.exp F ≤ Z₀ F s := by
  by_contra! hz
  have hu : 1 ≤ k₀ F s := by
    rw [kpow]
    exact Real.one_le_rpow (by rw [one_le_div (Z_pos ..)]; exact hz.le) Chart.m_pos.le
  have hl : 1/2 ≤ k₀ F s/p := (le_div_iff₀ pp).mpr (by linarith only [pBounds.2,hu])
  linarith only [Z_eq false F s, hz,hl,bp s,ht]

lemma kle {q : ℝ} (hq : q ≤ 1) (h : Real.exp F ≤ q*Z₀ F s) : k₀ F s ≤ q^729 := by
  have hl := (div_le_iff₀ (Z_pos ..)).mpr h
  have hp : 0 < Real.exp F/Z₀ F s := div_pos (Real.exp_pos _) (Z_pos ..)
  rw [kpow,←Real.rpow_natCast]
  exact (Real.rpow_le_rpow hp.le hl Chart.m_pos.le).trans
    (Real.rpow_le_rpow_of_exponent_ge (hp.trans_le hl) hq (by norm_num; linarith only [mBounds.1]))

private lemma p9 {u v w : ℝ} (h : 0 ≤ u) (h₁ : u^27 ≤ v) (h₂ : v^27 ≤ w) : u^729 ≤ w := by
  rw [show 729 = 27*27 from rfl,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₁ _).trans h₂

lemma k9 (h : Real.exp F ≤ (9843/10^4)*Z₀ F s) : k₀ F s ≤ 1/10^5 := by
  apply le_trans (kle (by norm_num) h)
  exact p9 (v := 652293/10^6) (by norm_num) (by norm_num) (by norm_num)

lemma k91 (h : Real.exp F ≤ (99671/10^5)*Z₀ F s) : k₀ F s ≤ 91/1000 := by
  apply le_trans (kle (by norm_num) h)
  exact p9 (v := 914868/10^6) (by norm_num) (by norm_num) (by norm_num)

lemma zup {u : ℝ} (hb : B₀ s ≤ u-1/10^5) (ht : Real.exp F ≤ (9843/10^4)*u) :
    Z₀ F s ≤ u := by
  by_contra! hn
  have hk := k9 (F:=F) (s:=s) (by linarith only [ht,hn])
  have hl : k₀ F s/p ≤ 1/10^5 := (div_le_iff₀ pp).mpr (by linarith only [hk,pBounds.1])
  linarith only [hl,Z_eq false F s,hn,hb]

lemma k_lower {u : ℝ} (ht : Real.exp F ≤ 1/5) (hl : u ≤ Real.exp F - B₀ s) :
    u ≤ k₀ F s := by
  have he := sub_nonneg.mpr (B_lt F s).le
  rw [keq]
  exact (show u ≤ Z₀ F s - B₀ s by linarith only [zl ht s,hl]).trans
    (le_mul_of_one_le_left he (Mid.C_one _))

lemma smallAt (ht : Real.exp F ≤ 11413/10^5) (hs : 89995/10^6 ≤ s) :
    k₀ F s ≤ 1/10^5 := by
  apply k9
  linarith only [ht,(bBoundsAt (89995/10^6)).1,bMono (by norm_num) hs,B_lt F s]

lemma UVleft {u : ℝ} (ht : Real.exp F ≤ 1/5) (hu : 0 ≤ u)
    (hb : B₀ s ≤ u*(Real.exp F - B₀ s)) : V (ratio F s) ≤ u := by
  refine (Vupper (ratio_gt F s)).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr (ratio_gt F s))]
  apply le_of_mul_le_mul_right _ (bp s)
  unfold ratio
  rw [mul_assoc, sub_mul,div_mul_cancel₀ _ (bp s).ne',one_mul]
  exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (zl ht _) _) hu)

lemma UVright {u : ℝ} (_hu : 0 ≤ u) (hb : u*J (ratio F s) ≤ 735) :
    u-1 ≤ U (ratio F s) := by
  have hg := ratio_gt F s
  have he : 1/ratio F s ≤ 1 := (div_le_one (by linarith only [hg])).mpr hg.le
  unfold U
  exact sub_le_sub (((le_div_iff₀ (Jpos hg)).mpr (hb.trans mBounds.1)).trans
    (sub_nonneg.mp (Tpos hg))) he

lemma j_bound {u : ℝ} (_hu : 0 ≤ u) (hk : k₀ F s ≤ u*B₀ s) :
    J (ratio F s) ≤ 1+737*u := by
  have hv : ratio F s-1 ≤ u := by
    have hl : k₀ F s/p ≤ k₀ F s := div_le_self (k_pos ..).le (Mid.C_one _)
    unfold ratio
    rw [sub_le_iff_le_add,div_le_iff₀ (bp s),Z_eq]
    linarith only [hl,hk]
  have hd := sub_pos.mpr (ratio_gt F s)
  unfold J
  linarith only [mul_le_mul mBounds.2 hv hd.le (by norm_num),hv]

lemma V02 (ht : 36/1000 ≤ Real.exp F) (hu : Real.exp F ≤ 1/5) :
    V (ratio F (2/100)) ≤ 5 :=
  UVleft hu (by norm_num) (by linarith only [ht,(bBoundsAt (2/100)).2])

lemma V076 (ht : 11/100 ≤ Real.exp F) (hu : Real.exp F ≤ 1/5) :
    V (ratio F (76/1000)) ≤ 5 :=
  UVleft hu (by norm_num) (by linarith only [ht,(bBoundsAt (76/1000)).2])

lemma U045 (hu : Real.exp F ≤ 44/1000) :
    729 ≤ U (ratio F (45/1000)) := by
  have hl := (bBoundsAt (45/1000)).1
  have hk := kle (s:=45/1000) (F:=F) (q:=93/100) (by norm_num)
    (by linarith only [hl,B_lt F (45/1000),hu])
  have hp : (93/100:ℝ)^729 ≤ 1/10^9 :=
    p9 (v:=1/5) (by norm_num) (by norm_num) (by norm_num)
  have hj := j_bound (s:=45/1000) (F:=F) (u:=1/10^6) (by norm_num) (by linarith only [hl,hk.trans hp])
  have hh := UVright (s:=45/1000) (F:=F) (u:=730) (by norm_num) (by linarith only [hj])
  linarith only [hh]

lemma U089 (hu : Real.exp F ≤ 11413/10^5) :
    679 ≤ U (ratio F (89995/10^6)) := by
  have hl := (bBoundsAt (89995/10^6)).1
  have hk := smallAt hu le_rfl
  have hj := j_bound (s:=89995/10^6) (F:=F) (u:=9/10^5) (by norm_num) (by linarith only [hl,hk])
  have hh := UVright (s:=89995/10^6) (F:=F) (u:=680) (by norm_num) (by linarith only [hj])
  linarith only [hh]

end
end LowChord.West
