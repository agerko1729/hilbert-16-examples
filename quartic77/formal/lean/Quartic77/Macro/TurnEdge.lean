import Quartic77.Macro.TurnDensity
import Quartic77.Macro.LOShift

/-! # The exponentially small remainder at the right contact -/
namespace Low77.Turn
open Quartic77.Fixed Set MeasureTheory Cap77.Geom
noncomputable section
set_option autoImplicit false
variable {F v : ℝ}

theorem a_size (i : Bool) : |a i| ≤ 6 := by
  cases i
  · change |(Data.a0:ℝ)| ≤ 6; exact_mod_cast Data.a0_size
  · change |(Data.a3:ℝ)| ≤ 6; exact_mod_cast Data.a3_size

theorem b_size (i : Bool) : |b i| ≤ 6 := by
  cases i
  · change |(Data.a1:ℝ)| ≤ 6; exact_mod_cast Data.a1_size
  · change |(Data.a4:ℝ)| ≤ 6; exact_mod_cast Data.a4_size

theorem c_size (i : Bool) : |c i| ≤ 6 := by
  cases i
  · change |(Data.a2:ℝ)| ≤ 6; exact_mod_cast Data.a2_size
  · change |(Data.a5:ℝ)| ≤ 6; exact_mod_cast Data.a5_size

theorem beta_size (i : Bool) : |beta i| ≤ 6 := by
  have h : 1 ≤ 2*(Chart.m+1) := by linarith only [Chart.m_pos]
  rw [beta,abs_div,abs_of_pos (zero_lt_one.trans_le h)]
  exact (div_le_self (abs_nonneg _) h).trans (c_size i)

theorem num_size (i : Bool) (hv : |v| ≤ 1) : |num i v| ≤ 24 := by
  have h := plus (plus (a_size i) (prod (b_size i) hv))
    (prod (plus (c_size i) (beta_size i)) (sq hv))
  exact h.trans (by norm_num)

structure High (F : ℝ) : Prop where
  span : Span F
  ql : 40/100 ≤ Qj F true
  qu : Qj F true ≤ 91/100
  kl : 40/100 ≤ Kj F true
  floor : -1 ≤ F

theorem normpow (hg : Good F) (j : Bool) (v : ℝ) :
    v^(2788:ℕ)/weight F = (v/Qj F j)^(2788:ℕ) / (Qj F j*Kj F j) := by
  have he : (Qj F j)^Chart.m * Kj F j = weight F := hg.weight_at j
  rw [div_pow,div_div,←he,EllipseRef77.power_m,show 2789=2788+1 from rfl,pow_succ (Qj F j) 2788,mul_assoc]

theorem High.pow_small (h : High F) (hl : 0 ≤ v) (hu : v ≤ 96/100*Qj F true) :
    v^(2788:ℕ)/weight F ≤ 1/10^47 := by
  have hq : 0 < Qj F true := (h.span.good.pos true).1
  have hp : (96/100:ℝ)^2788 ≤ 1/10^48 := by
    have hh : (96/100:ℝ)^58 ≤ 1/10 := by norm_num
    calc
      _ ≤ (96/100:ℝ)^(58*48) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
      _ = ((96/100:ℝ)^58)^48 := pow_mul _ _ _
      _ ≤ (1/10:ℝ)^48 := pow_le_pow_left₀ (by positivity) hh _
      _ = _ := one_div_pow _ _
  have hs := (pow_le_pow_left₀ (div_nonneg hl hq.le) ((div_le_iff₀ hq).mpr hu) 2788).trans hp
  have hk : 1/10 ≤ Qj F true * Kj F true :=
    le_trans (by norm_num) (mul_le_mul h.ql h.kl (by norm_num) hq.le)
  rw [normpow h.span.good true]
  exact (div_le_div₀ (by positivity) hs (by norm_num) hk).trans (by norm_num)

def ep (i : Bool) := X i (epX true)

theorem ep_range (i : Bool) : 0 ≤ ep i ∧ ep i ≤ 1 := by
  cases i
  · have h := Mid.w_plus (v:=epX true) (by simp)
    unfold ep; constructor <;> linarith only [h.1,h.2]
  · have h := Mid.u_plus (v:=epX true) (by simp)
    unfold ep; constructor <;> linarith only [h.1,h.2]

theorem ep_small : Q (epX true) ≤ 5/100 := by
  have h := (Bounds.QF (Bounds.EF true)).range 0 5 100 (by decide +kernel)
  push_cast at h
  exact h.2

theorem ep_core : |core (epX true)| ≤ 1 := by
  have h := (Bounds.coreF (Bounds.EF true)).range (-1) 1 1 (by decide +kernel)
  push_cast at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem Span.ep_order (h : Span F) (i : Bool) : Xj F i true ≤ ep i := by
  have hl := (interior_of_positive (h.good.pos true).2).2.le
  cases i
  · have he : 0 ≤ (Data.e:ℝ) := by exact_mod_cast (show 0 ≤ Data.e by linarith only [Data.e_bounds.1])
    change (Data.e:ℝ)*_ + _ ≤ (Data.e:ℝ)*_ + _
    exact add_le_add_left (mul_le_mul_of_nonneg_left hl he) _
  · have hc : 0 ≤ (Data.c:ℝ) := by exact_mod_cast (show 0 ≤ Data.c by linarith only [Data.c_bounds.1])
    change (Data.c:ℝ)*_ - _ ≤ (Data.c:ℝ)*_ - _
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hl hc) _

theorem Span.edge_low (h : Span F) (i : Bool) : -1 ≤ Xj F i true := by
  cases i
  · have hx : 0 ≤ x true F := by linarith only [h.good.right]
    have he : 0 ≤ (Data.e:ℝ) := by exact_mod_cast (show 0 ≤ Data.e by linarith only [Data.e_bounds.1])
    have hc : |(Data.c:ℝ)| ≤ 1 := by exact_mod_cast Data.c_size
    have hd : |(Data.d:ℝ)| ≤ 1 := by exact_mod_cast (show |Data.d| ≤ 1 by
      rw [abs_le]; constructor <;> linarith only [Data.d_bounds.1,Data.d_bounds.2])
    change -1 ≤ (Data.e:ℝ)*x true F + (Data.c:ℝ)*(- (Data.d:ℝ))
    linarith only [mul_nonneg he hx,(abs_le.mp (prod hc hd)).2]
  · exact le_trans (by norm_num) h.upper

theorem High.start (h : High F) (i : Bool) : B i (Xj F i true) ≤ (96/100)*Qj F true := by
  have hk : 37/1000 ≤ Kj F true/C i := by
    rw [le_div_iff₀ (C_pos i)]
    cases i
    · change 37/1000*(Data.p:ℝ) ≤ _
      linarith only [h.kl,Mid.p_range.2]
    · change 37/1000*(Data.q:ℝ) ≤ _
      linarith only [h.kl,Mid.q_range.2]
  have he : Qj F true - Kj F true / C i = B i (Xj F i true) := z0_eq i _
  linarith only [hk,h.qu,he]

theorem High.small_edge (h : High F) (i : Bool) (hv : v ∈ Icc (Xj F i true) (ep i)) :
    0 ≤ B i v ∧ B i v ≤ (96/100)*Qj F true := by
  have he : B i (ep i) = Q (epX true) := by
    rw [ep,←z0_eq,z0,show K (epX true)=0 from EllipseRef77.epX_K true,zero_div,sub_zero]
  cases i
  · have hw : MonotoneOn (B false) (Ici 0) := fun _ hu _ _ hh => by
      rw [B_eq,B_eq]
      have hp := Mid.d_pos
      have hc := C_pos false
      gcongr
    refine ⟨(EllipseRef77.zw_pos _).le,?_⟩
    by_cases hs : 0 ≤ v
    · linarith only [hw hs (ep_range false).1 hv.2,he,ep_small,h.ql]
    · have hp := hw (neg_nonneg.mpr (le_of_not_ge hs)) (neg_nonneg.mpr (h.span.west true).le)
        (neg_le_neg hv.1)
      have hm (w : ℝ) : B false (-w) = B false w := by rw [B_eq,B_eq,neg_sq]
      rw [hm,hm] at hp
      exact hp.trans (h.start false)
  · have hn := h.span.upper.trans hv.1
    exact ⟨(EllipseRef77.zu_pos true (mem_uIcc_of_le hn hv.2)).le,
      (Mid.B_down (by rw [abs_of_nonneg h.span.upper]; exact hv.1)).trans (h.start true)⟩

theorem High.edge_int (h : High F) (i : Bool) :
    |(∫ s in Xj F i true..ep i, P i (B i s))/weight F| ≤ 1/10^45 := by
  rw [←intervalIntegral.integral_div]
  have hd := Mid.integral_bound (f:=fun s => P i (B i s)/weight F) (M:=24/10^47)
    (h.span.ep_order i) (by
      intro s hs
      obtain ⟨hl,hu⟩ := h.small_edge i hs
      have hv : |B i s| ≤ 1 := by rw [abs_of_nonneg hl]; linarith only [hu,h.qu]
      have hh : |B i s^2788/weight F| ≤ 1/10^47 := by
        rw [abs_of_nonneg (div_nonneg (pow_nonneg hl _) (weight_pos F).le)]
        exact h.pow_small hl hu
      change |P i (B i s)/weight F| ≤ _
      rw [P_eq,mul_div_right_comm]
      exact (prod hh (num_size i hv)).trans (by norm_num))
  exact hd.trans (by linarith only [h.span.edge_low i,(ep_range i).2])

end
end Low77.Turn
