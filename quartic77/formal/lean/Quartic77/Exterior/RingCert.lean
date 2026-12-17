import Quartic77.Exterior.RingScale
import Quartic77.Macro.Levels
import Quartic77.Exterior.RingArc
import Quartic77.Exterior.AnnularWindow

/-! # Sign changes in three disjoint annular height intervals -/

namespace Ring77
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {F : ℝ}

def z₀ := Real.log EllipseRef77.A - 30000*Real.log 10/2788
def z₁ := z₀ + 3*Real.log 10/2788

theorem bonus_exp (F : ℝ) : bonus F = Real.exp (2788*(z₀-F)) := by
  rw [bonus, ←mul_neg,Low77.log_reference,←Real.exp_add]
  congr 1
  unfold z₀
  ring

private theorem ten : 2302/1000 ≤ Real.log 10 ∧ Real.log 10 ≤ 2303/1000 := by
  have h := (show Low77.LogOK 10 10 1 2302 2303 1000 by decide +kernel).bounds
    (x:=10) (by norm_num)
  push_cast at h
  exact h

private theorem log_A : -1 ≤ Real.log EllipseRef77.A ∧ Real.log EllipseRef77.A ≤ 0 := by
  have hq : 2 ≤ (Data.q:ℝ) := by linarith only [Chart.q_bounds.1]
  have ha : 1/2 ≤ EllipseRef77.A := by
    unfold EllipseRef77.A
    linarith only [one_div_le_one_div_of_le (by norm_num) hq]
  have hb : EllipseRef77.A ≤ 1 := by
    unfold EllipseRef77.A
    have hp : 0 ≤ 1/(Data.q:ℝ) := by positivity
    linarith only [hp]
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<1/2 by norm_num)
  exact ⟨by linarith only [h,Real.log_le_log (by norm_num) ha],
    Real.log_nonpos EllipseRef77.A_pos.le hb⟩


private theorem z_bounds : -26 < z₀ ∧ z₀ < z₁ ∧ z₁ < -24 := by
  unfold z₁ z₀
  refine ⟨?_,?_,?_⟩ <;> linarith only [log_A.1,log_A.2,ten.1,ten.2]

private theorem expTen (n : ℕ) : Real.exp (-((n:ℝ)*Real.log 10)) = 1/10^n := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div]

private theorem bonus_l : bonus z₀ = 1 := by rw [bonus_exp,sub_self,mul_zero,Real.exp_zero]
private theorem bonus_r : bonus z₁ = 1/1000 := by
  rw [bonus_exp,show 2788*(z₀-z₁) = -((3:ℕ)*Real.log 10) by unfold z₁; push_cast; ring,expTen]
  norm_num

private theorem bonus_pos (F : ℝ) : 0 < bonus F := by rw [bonus_exp]; exact Real.exp_pos _
private theorem tiny (h : -21 ≤ F) : bonus F ≤ 1/10^8 := by
  rw [bonus_exp,←expTen,Real.exp_le_exp]
  push_cast
  linarith only [z_bounds.2.1,z_bounds.2.2,h,ten.2]

private theorem deep (h : F ∈ Icc z₀ z₁) :
    1/1000 ≤ bonus F ∧ Real.exp F ≤ 1/10^10 := by
  constructor
  · rw [←bonus_r,bonus_exp,bonus_exp,Real.exp_le_exp]
    linarith only [h.2]
  · rw [←expTen,Real.exp_le_exp]
    push_cast
    linarith only [h.2,z_bounds.2.2,ten.2]

def y₀ := Real.log (3/1000)
private theorem by₀ : -5810/1000 ≤ y₀ ∧ y₀ ≤ -5808/1000 := by
  have h := (show Low77.LogOK 3 3 1000 (-5810) (-5808) 1000 by decide +kernel).bounds
    (x:=3/1000) (by norm_num)
  push_cast at h
  exact h
private theorem ey₀ : Real.exp y₀ = 3/1000 := Real.exp_log (by norm_num)

def y₁ := Real.log (39/10000)
private theorem by₁ : -5548/1000 ≤ y₁ ∧ y₁ ≤ -5545/1000 := by
  have h := (show Low77.LogOK 39 39 10000 (-5548) (-5545) 1000 by decide +kernel).bounds
    (x:=39/10000) (by norm_num)
  push_cast at h
  exact h
private theorem ey₁ : Real.exp y₁ = 39/10000 := Real.exp_log (by norm_num)

def w₀ := Real.log (1/1000000000)
private theorem bw₀ : -21000/1000 ≤ w₀ ∧ w₀ ≤ -20000/1000 := by
  have h := (show Low77.LogOK 1 1 1000000000 (-21000) (-20000) 1000 by decide +kernel).bounds
    (x:=1/1000000000) (by norm_num)
  push_cast at h
  exact h
private theorem ew₀ : Real.exp w₀ = 1/1000000000 := Real.exp_log (by norm_num)

def w₁ := Real.log (5/100000000)
private theorem bw₁ : -17000/1000 ≤ w₁ ∧ w₁ ≤ -16000/1000 := by
  have h := (show Low77.LogOK 5 5 100000000 (-17000) (-16000) 1000 by decide +kernel).bounds
    (x:=5/100000000) (by norm_num)
  push_cast at h
  exact h
private theorem ew₁ : Real.exp w₁ = 5/100000000 := Real.exp_log (by norm_num)

def left : Fin 3 → ℝ := ![y₀,w₀,z₀]
def right : Fin 3 → ℝ := ![y₁,w₁,z₁]
def dir : Fin 3 → ℝ := ![-1,1,-1]

theorem labels (i : Fin 3) :
    -26 < left i ∧ left i < right i ∧ right i < -5544/1000 := by
  fin_cases i <;> norm_num [left,right] <;>
    refine ⟨?_,?_,?_⟩ <;>
    linarith only [by₀.1,by₀.2,by₁.1,by₁.2,bw₀.1,bw₀.2,bw₁.1,bw₁.2,z_bounds.1,z_bounds.2.1,z_bounds.2.2]

theorem apart {i j : Fin 3} (h : i < j) : right j < left i := by
  fin_cases i <;> fin_cases j <;> norm_num [left,right] at * <;>
    linarith only [by₀.1,bw₁.2,bw₀.1,z_bounds.2.2]

theorem labels_band {i : Fin 3} (hf : F ∈ Icc (left i) (right i)) : F ∈ band :=
  ⟨by linarith only [hf.1,(labels i).1],by linarith only [hf.2,(labels i).2.2]⟩

private theorem sy₀ : 1 < test y₀ := by
  have hf : y₀ ∈ band := ⟨by linarith only [by₀.1], by linarith only [by₀.2]⟩
  have he := value_eq hf
  rw [ey₀] at he
  have ht := abs_le.mp (tail_large hf (by rw [ey₀]; norm_num)).1
  have hb := bonus_pos y₀
  linarith only [he,(leading_bounds hf).1,by₀.2,hb,ht.1]

private theorem sy₁ : test y₁ < -1 := by
  have hf : y₁ ∈ band := ⟨by linarith only [by₁.1], by linarith only [by₁.2]⟩
  have he := value_eq hf
  rw [ey₁] at he
  have ht := abs_le.mp (tail_large hf (by rw [ey₁]; norm_num)).1
  have hb := tiny (F:=y₁) (by linarith only [by₁.1])
  linarith only [he,(leading_bounds hf).2,by₁.1,hb,ht.2]

private theorem sw₀ : test w₀ < -1 := by
  have hf : w₀ ∈ band := ⟨by linarith only [bw₀.1], by linarith only [bw₀.2]⟩
  have he := value_eq hf
  rw [ew₀] at he
  have ht := tail_small hf (by rw [ew₀]; norm_num) false
  have hb := tiny (F:=w₀) (by linarith only [bw₀.1])
  linarith only [he,(leading_bounds hf).2,bw₀.1,hb,ht.2]

private theorem sw₁ : 1 < test w₁ := by
  have hf : w₁ ∈ band := ⟨by linarith only [bw₁.1], by linarith only [bw₁.2]⟩
  have he := value_eq hf
  rw [ew₁] at he
  have ht := tail_small hf (by rw [ew₁]; norm_num) false
  have hb := bonus_pos w₁
  linarith only [he,(leading_bounds hf).1,bw₁.2,hb,ht.1]

private theorem sz₀ : 1 < test z₀ := by
  have hz : z₀ ∈ Icc z₀ z₁ := ⟨le_rfl,z_bounds.2.1.le⟩
  have hf := labels_band (i:=2) hz
  have he := value_eq hf
  rw [bonus_l] at he
  have ht := tail_small hf (le_trans (deep hz).2 (by norm_num)) false
  have hl : 1 ≤ leading z₀ := by linarith only [(leading_bounds hf).1,z_bounds.2.1,z_bounds.2.2]
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos z₀).le
  linarith only [he,ht.1,mul_le_mul_of_nonneg_left hl (Real.exp_pos z₀).le]

private theorem sz₁ : test z₁ < -1 := by
  have hz : z₁ ∈ Icc z₀ z₁ := ⟨z_bounds.2.1.le,le_rfl⟩
  have hf := labels_band (i:=2) hz
  have he := value_eq hf
  rw [bonus_r] at he
  have ht := tail_small hf (le_trans (deep hz).2 (by norm_num)) false
  have hl : leading z₁ ≤ 4000000 := by linarith only [(leading_bounds hf).2,z_bounds.1,z_bounds.2.1]
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos z₁).le
  linarith only [he,ht.2,(deep hz).2,mul_le_mul_of_nonneg_left hl (Real.exp_pos z₁).le]

theorem signs (i : Fin 3) : dir i * test (left i) < -1 ∧ 1 < dir i * test (right i) := by
  fin_cases i <;> norm_num [left,right,dir] <;> constructor <;>
    linarith only [sy₀,sy₁,sw₀,sw₁,sz₀,sz₁]

theorem slope (i : Fin 3) (h : F ∈ Icc (left i) (right i)) : 1 < |deriv test F| := by
  have hf := labels_band h
  have he := deriv_eq hf
  rw [Chart.m_eq] at he
  have hp := (Real.exp_pos F).le
  have hu := mul_le_mul_of_nonneg_left (residue_bounds hf).2 hp
  have hl := mul_le_mul_of_nonneg_left (residue_bounds hf).1 hp
  fin_cases i
  · change F ∈ Icc y₀ y₁ at h
    have ha := Real.exp_le_exp.mpr h.1
    have hb := Real.exp_le_exp.mpr h.2
    rw [ey₀] at ha
    rw [ey₁] at hb
    have ht := (abs_le.mp (tail_large hf (by linarith only [hb])).2).1
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    apply lt_of_mul_lt_mul_left _ hp
    linarith only [he,ht,hu,ha,bonus_pos F]
  · change F ∈ Icc w₀ w₁ at h
    have hb := Real.exp_le_exp.mpr h.2
    rw [ew₁] at hb
    have ht := (tail_small hf (by linarith only [hb]) true).2
    have hh := tiny (F:=F) (by linarith only [h.1,bw₀.1])
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    apply lt_of_mul_lt_mul_left _ hp
    linarith only [he,ht,hl,hb,hh]
  · change F ∈ Icc z₀ z₁ at h
    have hd := deep h
    have ht := (tail_small hf (hd.2.trans (by norm_num)) true).1
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    apply lt_of_mul_lt_mul_left _ hp
    linarith only [he,ht,hu,hd.1,hp]


private theorem unit : 1/Annular77.G ≤ 1 :=
  (div_le_one Annular77.G_pos).mpr Annular77.G_one

private theorem nominal_slope (b : Bool) {h : ℝ} (hh : -h ∈ band) :
    |deriv (Annular77.Nominal.test b) h| = |deriv test (-h)| := by
  have ht := (test_der hh).differentiableAt.hasDerivAt.comp h (hasDerivAt_id' h).neg
  cases b
  · have he : HasDerivAt (Annular77.Nominal.test false) (-(deriv test (-h)*(-1))) h := ht.neg
    rw [he.deriv,mul_neg_one,neg_neg]
  · have he : HasDerivAt (Annular77.Nominal.test true) (deriv test (-h)*(-1)) h := ht
    rw [he.deriv,mul_neg_one,abs_neg]


private theorem strip_neg (b : Bool) (hf : F ∈ band) : -F ∈ Annular77.Scalar.strip b := by
  change 554/100 < -F ∧ -F < 30
  constructor <;> linarith only [hf.1,hf.2]

private theorem period (b : Bool) (hf : F ∈ band) :
    Annular77.nominalTest b (-F) = Annular77.Nominal.test b (-F) :=
  Annular77.Nominal.period (strip_neg b hf)

def certified (b : Bool) : Annular77.WindowData b 3 where
  lo j := -right j
  hi j := -left j
  sign j := if b then -dir j else dir j
  abs_sign j := by cases b <;> fin_cases j <;> norm_num [dir]
  windows j := by
    refine ⟨?_,neg_lt_neg (labels j).2.1,?_⟩
    · linarith only [(labels j).2.2]
    · unfold Annular77.hi
      linarith only [(labels j).1]
  separated := fun {j k} hjk => neg_lt_neg (apart hjk)
  left j := by
    have hf := labels_band (i:=j) (F:=right j) ⟨(labels j).2.1.le,le_rfl⟩
    rw [period b hf]
    cases b <;> simp only [Annular77.Nominal.test,Bool.false_eq_true,if_false,if_true,neg_neg] <;>
      linarith only [unit,(signs j).2]
  right j := by
    have hf := labels_band (i:=j) (F:=left j) ⟨le_rfl,(labels j).2.1.le⟩
    rw [period b hf]
    cases b <;> simp only [Annular77.Nominal.test,Bool.false_eq_true,if_false,if_true,neg_neg] <;>
      linarith only [unit,(signs j).1]
  slope j h hh := by
    have he : -h ∈ Icc (left j) (right j) := by
      constructor <;> linarith only [hh.1,hh.2]
    have hs := strip_neg b (labels_band he)
    rw [neg_neg] at hs
    have hd : deriv (Annular77.nominalTest b) h = deriv (Annular77.Nominal.test b) h :=
      Annular77.Nominal.slope hs
    rw [hd,nominal_slope b (labels_band he)]
    exact unit.trans_lt (slope j he)

end
end Ring77
