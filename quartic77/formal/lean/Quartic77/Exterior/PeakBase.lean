import Quartic77.Exterior.Sharp
import Quartic77.Flow.Bounds

/-!
# Peak coordinates for the two lobes between the conics
Adapted from Quartic75.Exterior.EPData and EPConstants.
-/
namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

def a := p + q*e^2/c^2
def u0 := q*e*d/(a*c^2)
def k0 := 1-p*q*d^2/(a*c^2)
def vmin := Real.sqrt (k0/a)
def v0 : ℝ := 49574/100000
def l := v0-u0
def k (v : ℝ) := a*v^2-k0
def Z (v u : ℝ) := 1-(1+k v)/q-(1-p/q)*u^2
def F0 := Real.log (Z v0 l) + Real.log (k v0)/Chart.m

def wSq (v u : ℝ) := (1-p*u^2+k v)/q
def w (v u : ℝ) := Real.sqrt (max (1/1000) (wSq v u))
def w0 (v : ℝ) := (d+e*(v-u0))/c
def g (v u : ℝ) := e-(c*p/q)*(u-(v-u0))/(w v u+w0 v)

lemma a_sharp : 248898886/10^8 ≤ a ∧ a ≤ 248898887/10^8 := by
  obtain ⟨pl,pu⟩ := p_sharp
  have hp : 0 < p := by linarith only [pl]
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨el,eu⟩ := e_sharp
  have he : 0 < e := by linarith only [el]
  unfold a
  constructor
  · calc
      _ ≤ (1013216801589/10^12:ℝ) + (10491530294528/10^12)*(351165231316/10^12)^2/(936313505358/10^12)^2 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1013216801590/10^12:ℝ) + (10491530294529/10^12)*(351165231317/10^12)^2/(936313505357/10^12)^2 := by gcongr
      _ ≤ _ := by norm_num

lemma k0_sharp : 60869980/10^8 ≤ k0 ∧ k0 ≤ 60869981/10^8 := by
  obtain ⟨pl,pu⟩ := p_sharp
  have hp : 0 < p := by linarith only [pl]
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨dl,du⟩ := d_sharp
  have hd : 0 < d := by linarith only [dl]
  obtain ⟨al,au⟩ := a_sharp
  have ha : 0 < a := by linarith only [al]
  unfold k0
  constructor
  · calc
      _ ≤ 1-(1013216801590/10^12:ℝ)*(10491530294529/10^12)*(283411314742/10^12)^2 /
          ((248898886/10^8)*(936313505357/10^12)^2) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1-(1013216801589/10^12:ℝ)*(10491530294528/10^12)*(283411314741/10^12)^2 /
          ((248898887/10^8)*(936313505358/10^12)^2) := by gcongr
      _ ≤ _ := by norm_num

theorem u0_bounds : 478/1000 < u0 ∧ u0 < 479/1000 := by
  obtain ⟨ql,qu⟩ := q_sharp
  have hq : 0 < q := by linarith only [ql]
  obtain ⟨el,eu⟩ := e_sharp
  have he : 0 < e := by linarith only [el]
  obtain ⟨cl,cu⟩ := c_sharp
  have hc : 0 < c := by linarith only [cl]
  obtain ⟨dl,du⟩ := d_sharp
  have hd : 0 < d := by linarith only [dl]
  obtain ⟨al,au⟩ := a_sharp
  have ha : 0 < a := by linarith only [al]
  unfold u0
  constructor
  · calc
      _ < (10491530294528/10^12:ℝ)*(351165231316/10^12)*(283411314741/10^12) /
          ((248898887/10^8)*(936313505358/10^12)^2) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (10491530294529/10^12:ℝ)*(351165231317/10^12)*(283411314742/10^12) /
          ((248898886/10^8)*(936313505357/10^12)^2) := by gcongr
      _ < _ := by norm_num

theorem a_bounds : 248/100 < a ∧ a < 250/100 := by
  constructor <;> linarith only [a_sharp.1,a_sharp.2]

theorem k0_bounds : 60/100 < k0 ∧ k0 < 61/100 := by
  constructor <;> linarith only [k0_sharp.1,k0_sharp.2]

theorem vmin_sq : a*vmin^2=k0 := by
  have ha : 0 < a := by linarith only [a_bounds.1]
  have hk : 0 < k0 := by linarith only [k0_bounds.1]
  rw [vmin,Real.sq_sqrt (div_pos hk ha).le,mul_div_cancel₀ _ ha.ne']

theorem vmin_bounds : 494/1000 < vmin ∧ vmin < 495/1000 := by
  have hv : 0 ≤ vmin := Real.sqrt_nonneg _
  have hl := mul_le_mul_of_nonneg_right a_sharp.1 (sq_nonneg vmin)
  have hu := mul_le_mul_of_nonneg_right a_sharp.2 (sq_nonneg vmin)
  rw [vmin_sq] at hl hu
  constructor <;> nlinarith only [hl,hu,hv,k0_sharp.1,k0_sharp.2]

theorem l_bounds : 16/1000 < l ∧ l < 2/100 := by
  unfold l v0
  constructor <;> linarith only [u0_bounds.1,u0_bounds.2]

theorem kref_bounds : 29/10000 < k v0 ∧ k v0 < 31/10000 := by
  unfold k v0
  constructor <;> linarith only [a_sharp.1,a_sharp.2,k0_sharp.1,k0_sharp.2]

theorem pq_bounds : 9/10 < 1-p/q ∧ 1-p/q < 1 := by
  have hp : 0 < p := by linarith only [p_bounds.1]
  have hq : 0 < q := by linarith only [q_bounds.1]
  have hh : p/q < 1/10 := (div_lt_iff₀ hq).mpr (by linarith only [p_bounds.2,q_bounds.1])
  constructor <;> linarith only [hh,div_pos hp hq]

theorem Zref_bounds : 903/1000 < Z v0 l ∧ Z v0 l < 905/1000 := by
  have hq : 0 < q := by linarith only [q_bounds.1]
  have hl : 95/1000 < (1+k v0)/q := (lt_div_iff₀ hq).mpr (by linarith only [q_bounds.2,kref_bounds.1])
  have hu : (1+k v0)/q < 96/1000 := (div_lt_iff₀ hq).mpr (by linarith only [q_bounds.1,kref_bounds.2])
  have h₁ := mul_le_mul_of_nonneg_right pq_bounds.1.le (sq_nonneg l)
  have h₂ := mul_le_mul_of_nonneg_right pq_bounds.2.le (sq_nonneg l)
  unfold Z
  constructor <;> nlinarith only [hl,hu,h₁,h₂,l_bounds.1,l_bounds.2]

theorem w0_pos {v : ℝ} (h : vmin ≤ v) : 0 < w0 v := by
  have he : 0 < e := by linarith only [e_bounds.1]
  have hc : 0 < c := by linarith only [c_bounds.1]
  have hd : 0 < d := by linarith only [d_bounds.1]
  have hv : 0 < v-u0 := by linarith only [h,vmin_bounds.1,u0_bounds.2]
  unfold w0
  positivity

theorem F0_bounds : -(112/1000) < F0 ∧ F0 ≤ 0 := by
  have hz : 0 < Z v0 l := by linarith only [Zref_bounds.1]
  have hk : 0 < k v0 := by linarith only [kref_bounds.1]
  have hm := Chart.m_pos
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hl
  have hw : (Z v0 l)⁻¹ < 1108/1000 := by
    rw [←one_div,div_lt_iff₀ hz]
    linarith only [Zref_bounds.1]
  have hq := Real.log_le_log (show (0:ℝ)<(2^9)⁻¹ by norm_num)
    (show (2^9:ℝ)⁻¹ ≤ k v0 by linarith only [kref_bounds.1])
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hq
  have hr : -(4/1000) < Real.log (k v0)/Chart.m := (lt_div_iff₀ hm).mpr (by
    linarith only [hq,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Chart.m_bounds.1])
  unfold F0
  constructor
  · linarith only [hl,hw,hr]
  · exact add_nonpos (Real.log_nonpos hz.le (by linarith only [Zref_bounds.2]))
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hk.le (by linarith only [kref_bounds.2])) hm.le)

theorem amt : |F0| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [F0_bounds.1,F0_bounds.2]

end
end Peak77
