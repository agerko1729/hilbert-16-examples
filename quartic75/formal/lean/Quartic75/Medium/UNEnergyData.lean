import Quartic75.Medium.UNData
import Quartic75.Medium.LNEnergyData

/-! # The conics and the unclipped height on the upper tile -/
namespace Mid75.Upper.Geom
open Quartic75
noncomputable section

def u (X t : ℝ) := Aux.U (point X t).1 (point X t).2
def w (X t : ℝ) := Aux.W (point X t).1 (point X t).2
def Z (X t : ℝ) := Aux.Q (u X t) (w X t)
def L (b : Bool) (X t : ℝ) := Mid75.Geom.sl (u X t) (w X t) (ep b)
def Zi (i : Bool) (X t : ℝ) := Mid75.Geom.zi i (u X t) (w X t)
def Li (b i : Bool) (X t : ℝ) := Mid75.Geom.li i (u X t) (w X t) (ep b)

theorem Qid (X t : ℝ) : Z X t = 1 - (point X t).1^2 - (point X t).2^2 :=
  Chart.Q_formula _ _

theorem Lid (X t : ℝ) : L false X t = Chart.K (point X t).1 (point X t).2 := by
  simp only [L,Mid75.Geom.sl,ep,Bool.false_eq_true,if_false,zero_mul,add_zero]
  rfl

variable {X t : ℝ} {b : Bool}

theorem radius (h : tile X t) : u X t^2 + w X t^2 ≤ 76/1000 := by
  have he := Qid X t
  unfold Z Aux.Q at he
  unfold tile at h
  linarith only [h,he]

theorem sizes (h : tile X t) : |u X t| ≤ 28/100 ∧ |w X t| ≤ 28/100 := by
  have he := radius h
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [he,sq_nonneg (u X t),sq_nonneg (w X t)]

theorem perturbation (h : tile X t) : |ep b * Aux.shift (u X t) (w X t)| ≤ 1/1000 := by
  have hs := Mid75.Geom.shift_size ((sizes h).1.trans (by norm_num))
    ((sizes h).2.trans (by norm_num))
  exact (Mid75.Geom.prod (Mid75.Geom.ep_size b) hs).trans (by norm_num)

theorem L_lower (h : tile X t) :
    1 - 1254/100*(u X t^2+w X t^2)-1/1000 ≤ L b X t := by
  have hp := mul_le_mul_of_nonneg_right
    (show (Data.p:ℝ) ≤ 1254/100 by linarith only [Chart.p_bounds.2]) (sq_nonneg (u X t))
  have hq := mul_le_mul_of_nonneg_right Chart.q_bounds.2.le (sq_nonneg (w X t))
  unfold L Mid75.Geom.sl Aux.K
  linarith only [hp,hq,(abs_le.mp (perturbation (b:=b) h)).1]

theorem L_upper (b : Bool) (X t : ℝ) : L b X t ≤ 1+1/1000 := by
  have h (A P x : ℝ) (hA : |A| ≤ 100) (hP : 1 ≤ P) : ep b * A*x - P*x^2 ≤ 1/2000 := by
    have hh := (le_abs_self _).trans (Mid75.Geom.sq (Mid75.Geom.prod (Mid75.Geom.ep_size b) hA))
    nlinarith only [hh,sq_nonneg (2*x-ep b*A),
      mul_le_mul_of_nonneg_right hP (sq_nonneg x)]
  have h1 := h _ _ (u X t) Mid75.Geom.uU (show (1:ℝ) ≤ Data.p by linarith only [Chart.p_bounds.1])
  have h2 := h _ _ (w X t) Mid75.Geom.uW (show (1:ℝ) ≤ Data.q by linarith only [Chart.q_bounds.1])
  unfold L Mid75.Geom.sl Aux.K Aux.shift
  linarith only [h1,h2]

theorem range (h : tile X t) : 92/100 ≤ Z X t ∧ Z X t ≤ 1 ∧ 4/100 ≤ L b X t ∧ L b X t ≤ 2 := by
  have r := radius h
  have l := L_lower (b:=b) h
  have k := L_upper b X t
  unfold Z Aux.Q
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,sq_nonneg (u X t),sq_nonneg (w X t),l,k]

theorem Zpos (h : tile X t) : 0 < Z X t := by linarith only [(range (b:=false) h).1]
theorem Lpos (h : tile X t) : 0 < L b X t := by linarith only [(range (b:=b) h).2.2.1]
theorem inside (h : tile X t) : 91/100 < Z X t ∧ 2/100 < L b X t := by
  have hb := range (b:=b) h
  constructor <;> linarith only [hb.1,hb.2.2.1]

theorem F_formula (b : Bool) (X t : ℝ) :
    F b X t = Real.log (max (91/100) (Z X t)) + Real.log (max (2/100) (L b X t))/Chart.m := rfl

theorem F_eq (h : tile X t) :
    F b X t = Real.log (Z X t) + Real.log (L b X t)/Chart.m := by
  rw [F_formula,max_eq_right (inside (b:=b) h).1.le,max_eq_right (inside (b:=b) h).2.le]

theorem unclip (h : tile X t) :
    0 < Chart.Q (point X t).1 (point X t).2 ∧
    0 < Chart.K (point X t).1 (point X t).2 ∧
    F false X t = Dyadic.ChordForm.height (Aux.U (point X t).1 (point X t).2)
      (Aux.W (point X t).1 (point X t).2) := by
  refine ⟨Zpos h,Lid X t ▸ Lpos (b:=false) h,?_⟩
  rw [F_eq h,Lid]
  rfl

theorem unclip_true (h : tile X t) :
    0 < Chart.Q (point X t).1 (point X t).2 ∧
    0 < Chart.Kstar (point X t).1 (point X t).2 ∧
    F true X t = Aux.fstar (point X t).1 (point X t).2 := by
  refine ⟨Zpos h,Lpos (b:=true) h,?_⟩
  rw [F_eq h,Aux.fstar,Real.log_abs,Mid75.Geom.nu_eq]
  change _ = Real.log (Z X t) + 1/Chart.m * Real.log (L true X t)
  ring

end
end Mid75.Upper.Geom
