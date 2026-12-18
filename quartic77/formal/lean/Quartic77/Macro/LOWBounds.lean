import Quartic77.Macro.LOWCorrection
import Quartic77.Macro.MarkNumbers
import Quartic77.Macro.SmallMass

/-! # Bounds on the two translated W arcs -/
namespace Low77.West
open Quartic77.Fixed Set
noncomputable section
variable {F s r : ℝ}
local notation "PV" => Mid.Prim.V

lemma monoPV : Monotone PV := by
  exact (strictMono_of_deriv_pos (fun s => by
    rw [(Mid.Prim.derivative s).deriv]
    exact w_pos s)).monotone

lemma integrate' (F r : ℝ) : (∫ s in 0..r, D false F s) =
    PV (w F r) - PV (w F 0) + (∫ s in 0..r, corr F s) + (∫ s in 0..r, gap F s) := by
  rw [integrate,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Mid.Prim.derivative t) (Mid.Prim.cont.intervalIntegrable _ _)]

theorem lower (h : Low F) : 511300 - 2*PV (w F 0) ≤ total D false F := by
  have hp (r : ℝ) (hr : 0 ≤ r) : PV r - PV (w F 0) ≤ ∫ s in 0..r, D false F s := by
    rw [integrate']
    have h₁ := intervalIntegral.integral_nonneg_of_forall (μ:=MeasureTheory.volume) hr (corr_pos F)
    have h₂ := intervalIntegral.integral_nonneg_of_forall (μ:=MeasureTheory.volume) hr (gap_pos F)
    linarith only [monoPV (sw F r),h₁,h₂]
  have h₁ := hp (-X false (x false F)) (by linarith only [(Mid.w_minus (h.loc' false)).1])
  have h₂ := hp (X false (x true F)) (by linarith only [(Mid.w_plus (h.loc' true)).1])
  rw [Mid.Prim.odd] at h₁
  rw [total,split (Ds_cont false F) (D_even F)]
  linarith only [h₁,h₂,(Mid.w_ends (h.loc' false) (h.loc' true)).1]

lemma small_rad (ht : Real.exp F ≤ 44/1000) (hr : 62254/10^6 ≤ r) :
    (w F r)^2 ≤ r^2 + 1/10^17 := by
  rw [wsq,rad_eq]
  have hk := Mid.k_small (F:=F) (i:=false) (s:=r)
    (by linarith only [ht,(bBoundsAt (62254/10^6)).1,bMono (by norm_num) hr])
  have hh := div_le_self (k_pos false F r).le (show 1 ≤ d false by linarith only [dBounds.1])
  linarith only [hh,hk]

lemma header (h : Low F) (ht : Real.exp F ≤ 44/1000) :
    PV (w F (-X false (x false F))) + PV (w F (X false (x true F))) ≤ 511500 := by
  have hm := Mid.w_minus (h.loc' false)
  have hp := Mid.w_plus (h.loc' true)
  have ha : w F (-X false (x false F)) ≤ 30870/100000 := by
    have ht' := small_rad ht (r:=(-X false (x false F))) (by linarith only [hm.1])
    nlinarith only [ht',pow_le_pow_left₀ (by linarith only [hm.1]) hm.2 2]
  have hb : w F (X false (x true F)) ≤ 6226/100000 := by
    have ht' := small_rad ht hp.1
    nlinarith only [ht',pow_le_pow_left₀ (by linarith only [hp.1]) hp.2 2]
  linarith only [monoPV ha,monoPV hb,Mid.Prim.markU,Mid.Prim.markV]

theorem upper {c g : ℝ} (h : Low F) (ht : Real.exp F ≤ 44/1000) (hc : 0 ≤ c)
    (hu : ∀ s ∈ Icc (0:ℝ) (31/100), corr F s ≤ c)
    (hg : ∀ r ∈ Icc (6/100:ℝ) (31/100), (∫ s in 0..r, gap F s) ≤ g) :
    total D false F ≤ 511500 - 2*PV (w F 0) + c + 2*g := by
  have hm := Mid.w_minus (h.loc' false)
  have hp := Mid.w_plus (h.loc' true)
  have hd (r : ℝ) (hr : r ∈ Icc (6/100:ℝ) (31/100)) :
      (∫ s in 0..r, D false F s) ≤ PV (w F r) - PV (w F 0) + c/2 + g := by
    have e := int_upper (v:=r) (by linarith only [hr.1]) (corr_cont F)
      (fun s hs => hu s ⟨hs.1,hs.2.trans hr.2⟩)
    rw [integrate']
    linarith only [e,hg r hr,mul_le_mul_of_nonneg_right hr.2 hc,hc]
  have h₁ := hd (-X false (x false F)) ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
  have h₂ := hd (X false (x true F)) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  rw [total,split (Ds_cont false F) (D_even F)]
  linarith only [h₁,h₂,header h ht]

theorem at14 (h : Low F) (ht : Real.exp F = 14/1000) : 329300 ≤ total D false F := by
  have hl := (bBoundsAt (113/10000)).1
  have hw : w F 0 ≤ 113/10000 :=
    w_le (by norm_num) (zup (by linarith only [hl,(bBoundsAt 0).2]) (by linarith only [hl,ht]))
  linarith only [lower h,monoPV hw,Mid.Prim.mark14]

theorem at485 (h : Low F) (ht : Real.exp F = 485/10000) : 28560 ≤ total D false F := by
  have hl := (bBoundsAt (6224/100000)).1
  have hw : w F 0 ≤ 6224/100000 :=
    w_le (by norm_num) (zup (by linarith only [hl,(bBoundsAt 0).2]) (by linarith only [hl,ht]))
  linarith only [lower h,monoPV hw,Mid.Prim.mark485]

theorem at18 (h : Low F) (ht : Real.exp F = 18/1000) : total D false F ≤ 202000 := by
  have hu := upper h (by linarith only [ht]) (c:=6500) (g:=135) (by norm_num)
    (fun _ hs => corr_mid ht hs)
    (fun _ hr => up_mid ht.ge ht.le (by linarith only [hr.1]) hr.2)
  linarith only [hu,monoPV (mark_mid ht 0),Mid.Prim.mark18]

theorem at44 (h : Low F) (ht : Real.exp F = 44/1000) : total D false F ≤ 37700 := by
  have hu := upper h ht.le (c:=540) (g:=23) (by norm_num)
    (fun _ hs => corr_high ht hs)
    (fun _ hr => up_high ht.ge h.ceiling (by linarith only [hr.1]) hr.2)
  linarith only [hu,monoPV (mark_high ht 0),Mid.Prim.mark44]

theorem gap_mid (h : Low F) (hl : 14/1000 ≤ Real.exp F) (hr : Real.exp F ≤ 18/1000) :
    110 ≤ total D false F - total A false F := by
  rw [total,total,gap_split]
  have h₁ := low_mid hl hr (r:=(-X false (x false F))) (by linarith only [(Mid.w_minus (h.loc' false)).1])
  have h₂ := low_mid hl hr (r:=(X false (x true F))) (by linarith only [(Mid.w_plus (h.loc' true)).1])
  linarith only [h₁,h₂]

theorem gap_high (h : Low F) (hl : 44/1000 ≤ Real.exp F) :
    total D false F - total A false F ≤ 46 := by
  rw [total,total,gap_split]
  have hm := Mid.w_minus (h.loc' false)
  have hp := Mid.w_plus (h.loc' true)
  have h₁ := up_high hl h.ceiling (r:=(-X false (x false F))) (by linarith only [hm.1]) (by linarith only [hm.2])
  have h₂ := up_high hl h.ceiling (r:=(X false (x true F))) (by linarith only [hp.1]) (by linarith only [hp.2])
  linarith only [h₁,h₂]

end
end Low77.West
