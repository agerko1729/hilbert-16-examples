import Quartic77.Upper.Chord.ArcEnvelope
import Quartic77.Upper.Chord.ArcDomain

/-! # Estimates near the large positive wall crossing -/
namespace Low77.Last
open Set Turn Quartic77.Fixed
noncomputable section
variable {F s z : ℝ}

structure EndBand (F : ℝ) : Prop where
  region : F ∈ Exact.middle
  right : 904/1000 ≤ x true F

theorem EndBand.good (h : EndBand F) : Good F := Exact.middle_good h.region

theorem EndBand.bbox (h : EndBand F) : x true F ∈ Icc (904/1000:ℝ) (932941/10^6) :=
  ⟨h.right,by linarith only [(interior_of_positive (h.good.pos true).2).2,ep_right.2]⟩

theorem EndBand.endX (h : EndBand F) :
    X true (x true F) ∈ Icc (94/100:ℝ) (97305/10^5) ∧ 0 ≤ X false (x true F) := by
  have hr := Bounds.intF 904000 932941 (10^6) (by norm_num) (x:=x true F) (by
    push_cast;constructor <;>linarith only [h.bbox.1,h.bbox.2])
  have hu := (Bounds.XF true hr).range 94000 97305 (10^5) (by decide +kernel)
  have hw := (Bounds.XF false hr).range 0 1 1 (by decide +kernel)
  push_cast at hu hw
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hu.1,hu.2,hw.1]

theorem k_le_one (t : ℝ) : K t ≤ 1 := by
  change 1-(Data.p:ℝ)*(X true t)^2 - (Data.q:ℝ)*(X false t)^2 ≤ 1
  have p := C_pos false
  have q := C_pos true
  change 0 < (Data.p:ℝ) at p
  change 0 < (Data.q:ℝ) at q
  linarith only [mul_nonneg p.le (sq_nonneg (X true t)),mul_nonneg q.le (sq_nonneg (X false t))]

theorem EndBand.loc (h : EndBand F) : |x false F-epX false| ≤ 1/10^12 := by
  have hr := (h.good.pos true).1
  have ht := (Arc.walls h.good false).1
  have hi := h.good.left
  have he := Bounds.intF (-124) 0 1000 (by norm_num) (x:=x false F)
    (by push_cast;constructor <;>linarith only [ht,hi])
  have hl := (Bounds.QF he).range 90 100 100 (by decide +kernel)
  push_cast at hl
  have hq : 0 < Q (x false F) := (h.good.pos false).1
  have hu : Q (x true F) ≤ 1/5 := by
    rw [Q_eq];nlinarith only [sq_nonneg (Data.d:ℝ),h.right]
  have hz : Q (x true F)/Q (x false F) ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith only [hl.1,hu])
  have hk : K (x false F) ≤ 1/10^15 := by
    rw [←Arc.pressure_at h.good,kAt]
    have hj : (Q (x true F) / Q (x false F))^2789 ≤ (1/2:ℝ)^50 :=
      (pow_le_pow_left₀ (by positivity) hz _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
    have ha := mul_le_mul (k_le_one (x true F)) hj (by positivity) (by norm_num)
    exact ha.trans (by norm_num)
  have hL : 0 ≤ x false F - epX false := (Fractions.distances (h.good.pos false).2).1.le
  have hR : 1/2 ≤ epX true-x false F := by linarith only [hi,ep_right.1]
  have hA : 2 ≤ Quartic77.Fixed.Dyadic.Contact.a := by linarith only [a_range.1]
  rw [K_split] at hk
  rw [abs_of_nonneg hL]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right hA hL) hR (by norm_num) (by positivity)
  linarith only [hh,hk]

theorem ceiling (h : Good F) (s : ℝ) : Z true F s ≤ 1 := by
  by_contra! hv
  have hp := (Arc.q_range (Arc.walls h true)).2
  have he := kAt_anti h (h.pos true).1 (hp.trans hv.le)
  rw [Arc.pressure h,Arc.pressure_at h] at he
  have hu : d true ≤ 0 := by
    change -d false ≤ 0; exact neg_nonpos.mpr West.dp.le
  linarith only [mul_lt_mul_of_pos_left hv (C_pos true),he,k_le_one (x true F),
    conic true F s,mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg s)]

theorem U_bound (h : Good F) (hz : 0 < z) (hs : z ≤ B true s) : |A true F s| ≤ 34/(10*z^2) := by
  have hp := Z_pos true F s
  have ht := hs.trans (Mid.b_lt_z true F s).le
  have hc : 10 ≤ C true := by change 10 ≤ (Data.q:ℝ);linarith only [Mid.q_range.1]
  rw [A,abs_div,abs_of_pos (mul_pos hp (den_pos _ _ _))]
  refine div_le_div₀ (by norm_num) (Mid.U_poly hp.le (ceiling h s)) (by positivity) ?_
  have hq := mul_le_mul hc (pow_le_pow_left₀ hz.le ht 2) (sq_nonneg _) (C_pos true).le
  linarith only [hq,mul_pos hp (mul_pos Chart.m_pos (k_pos true F s))]

open Mid in
theorem EndBand.U (h : EndBand F) : total A true F ≤ 190 := by
  obtain ⟨ul,ur⟩ := u_minus h.loc
  obtain ⟨vl,vr⟩ := h.endX.1
  have o₁ : X true (x false F) ≤ 85/100 := by linarith only [ur]
  have o₂ : (85/100:ℝ) ≤ 94/100 := by norm_num
  have h₁ := integral_bound (M:=60) (f:=A true F) o₁ (fun s hs =>
    (Last.U_bound h.good (by norm_num) (B_first.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1,ul],hs.2⟩)))).trans (by norm_num))
  have h₂ := integral_bound (M:=340) (f:=A true F) o₂ (fun s hs =>
    (Last.U_bound h.good (by norm_num) (B_second.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1],hs.2⟩)))).trans (by norm_num))
  have h₃ := integral_bound (M:=1500) (f:=A true F) vl (fun s hs =>
    (Last.U_bound h.good (by norm_num) (B_end.trans (B_down (abs_le.mpr
      ⟨by linarith only [hs.1],hs.2.trans vr⟩)))).trans (by norm_num))
  have mint (u v : ℝ) := (As_cont true F).intervalIntegrable (μ:=MeasureTheory.volume) u v
  rw [total,←intervalIntegral.integral_add_adjacent_intervals (mint _ (94/100)) (mint _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (mint _ (85/100)) (mint _ _)]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2,ul,vr]

end
end Low77.Last
