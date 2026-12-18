import Quartic77.Upper.Safe
import Quartic77.LogCheck

/-! Height and its drift on any nonconstant periodic orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Clear
open Cap77 (eps eps_pos)
theorem log10 : Real.log 10 ≤ 2303/1000 := by
  have h := (show Low77.LogOK 10 10 1 2302 2303 1000 by decide +kernel).bounds (x:=10) (by norm_num)
  push_cast at h
  exact h.2

theorem Safe.floor {x y : ℝ} (h : Safe x y) : -(119/4) < energy x y := by
  have he := Real.log_lt_log (dec_pos _) h.lower
  rw [h.log_eq,dec,Real.log_pow,one_div,Real.log_inv] at he
  push_cast at he
  linarith only [log10,he]

theorem Safe.ceiling {x y : ℝ} (h : Safe x y) : energy x y < 0 := by
  have hu := Real.log_le_sub_one_of_pos h.posQ
  have hv := Real.log_le_sub_one_of_pos (abs_pos.mpr h.nzK)
  have hw := Real.log_le_sub_one_of_pos (abs_pos.mpr h.off)
  rw [Real.log_abs] at hv hw
  have hi := mul_le_mul_of_nonneg_left (show Real.log (L y) ≤ 2 by linarith only [hw,h.disk.Lsmall]) eps_pos.le
  unfold energy
  rcases le_total (K x y) 0 with hk|hk
  · have ha := Ell.Qhigh (hk.trans (by norm_num))
    have hb : |K x y| ≤ 60 := h.disk.rot.Kb
    linarith only [ha,hb,hu,hv,hi,eps_small]
  rw [abs_of_nonneg hk] at hv
  have he : K x y ≤ 1 := by
    have he : K x y ≤ 1-101/100*(x^2+y^2) := K_upper _ _
    linarith only [he,sq_nonneg x,sq_nonneg y]
  rcases le_total |y| (1/2) with hy|hy
  · have hh : |L y| ≤ 8/10 := by
      change |y+Fixed.Data.d| ≤ _
      rw [abs_le]; constructor <;>
        linarith only [(abs_le.mp hy).1,(abs_le.mp hy).2,Fixed.Chart.d_bounds.1,Fixed.Chart.d_bounds.2]
    have hj := mul_neg_of_pos_of_neg eps_pos (show Real.log (L y) < 0 by linarith only [hw,hh])
    linarith only [Qle x y,hu,hv,he,hj]
  have hh : Q x y ≤ 3/4 := by
    unfold Q;rw [Fixed.Chart.Q_formula]
    nlinarith only [hy,sq_abs y,sq_nonneg x]
  linarith only [hu,hh,he,hv,hi,eps_small]

theorem log_change {δ a b : ℝ} (hd : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b) :
    δ*|Real.log a-Real.log b| ≤ |a-b| := by
  have aux (a b : ℝ) (ha : δ ≤ a) (hb : δ ≤ b) (hh : b ≤ a) :
      δ*|Real.log a-Real.log b| ≤ |a-b| := by
    have hp := hd.trans_le hb
    have hp' := hd.trans_le ha
    have hn := Real.log_le_log hp hh
    have h := Real.log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at h
    have ht := (le_div_iff₀ hp).mp (show Real.log a-Real.log b+1 ≤ a/b by linarith only [h])
    rw [abs_of_nonneg (sub_nonneg.mpr hn),abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith only [ht,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hn)]
  rcases le_total b a with hh|hh
  · exact aux a b ha hb hh
  · rw [abs_sub_comm (Real.log a),abs_sub_comm a]; exact aux b a hb ha hh

theorem scaled {x : ℝ} (h : dec 36004 * x ≤ 10^12 * eps) : x ≤ (10:ℝ)^50000 * eps := by
  apply le_of_mul_le_mul_left _ (dec_pos 36004)
  apply h.trans
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ eps_pos.le
  rw [dec,one_div_pow,one_div_mul_eq_div,le_div_iff₀ (pow_pos (show (0:ℝ)<10 by norm_num) _),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)
end Clear

namespace ChartLoop
open Clear
variable {Γ : Set Plane} (l : ChartLoop Γ)

theorem energy_osc (hp : PeriodicOrbit Concrete.system Γ) (t u : ℝ) :
    |energy (l.x t) (l.y t)-energy (l.x u) (l.y u)| ≤ 10^50000 * Cap77.eps := by
  have ht := l.safe hp t
  have hu := l.safe hp u
  have hm := (abs_abs_sub_abs_le_abs_sub _ _).trans (l.oscJ u t)
  have hj : |mass (l.x t) (l.y t)-mass (l.x u) (l.y u)| ≤ 10^10 * Cap77.eps := by
    have ha : abs (|l.sumJ t|-mass (l.x t) (l.y t)) ≤ 3300*Cap77.eps := ht.nearJ
    have hb : abs (|l.sumJ u|-mass (l.x u) (l.y u)) ≤ 3300*Cap77.eps := hu.nearJ
    rw [abs_le] at ha hb hm ⊢
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hm.1,hm.2,Cap77.eps_pos]
  have lo := dec_le (n:=36001) (m:=36004) (by decide)
  have he := (log_change (dec_pos 36004) (lo.trans ht.lower.le) (lo.trans hu.lower.le)).trans hj
  rw [ht.log_eq,hu.log_eq,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2789)] at he
  apply scaled
  linarith only [he,Cap77.eps_pos]

theorem regions (hp : PeriodicOrbit Concrete.system Γ) :
    (∀ t, 0 < K (l.x t) (l.y t)) ∨ (∀ t, K (l.x t) (l.y t) < 0) := by
  by_contra! hh
  obtain ⟨⟨t,ht⟩,⟨u,hu⟩⟩ := hh
  obtain ⟨v,hv⟩ := intermediate_value_univ t u l.k₀_c ⟨ht,hu⟩
  exact (l.safe hp v).nzK hv
end ChartLoop

end
end Quartic77.Upper
