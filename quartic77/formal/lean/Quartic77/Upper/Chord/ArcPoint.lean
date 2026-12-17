import Quartic77.Upper.Chord.Guard
import Quartic77.Macro.TurnEdge

/-! # Comparing a numerical path to both exact conic branches -/
namespace Low77.Arc
open Set Turn Quartic77.Fixed
noncomputable section
variable {z p t e l F I u : ℝ}

theorem size_C (i : Bool) : 1 ≤ C i ∧ C i ≤ 11 := by
  cases i
  · change 1 ≤ (Data.p:ℝ) ∧ (Data.p:ℝ) ≤ 11
    constructor <;> linarith only [Chart.p_bounds.1,Chart.p_bounds.2]
  · change 1 ≤ (Data.q:ℝ) ∧ (Data.q:ℝ) ≤ 11
    constructor <;> linarith only [Chart.q_bounds.1,Chart.q_bounds.2]

theorem pressure (hf : Good F) (i : Bool) (t : ℝ) : kAt F (Z i F t) = k i F t := by
  rw [kAt_eq hf,←weight_eq i F t,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (Z_pos _ _ _) _).ne']

theorem conic_tube (hf : Good F) (i : Bool) (hz : 0 < z) (hp : |p-kAt F z| ≤ e)
    (hr : |C i*z-p-(C i-1+d i*t^2)| ≤ l) :
    |z-Z i F t| ≤ l+e ∧ |p-k i F t| ≤ l+e := by
  have h := conic i F t
  have hc := (size_C i).1
  have hl := (abs_nonneg _).trans hr
  have he := (abs_nonneg _).trans hp
  obtain ⟨pa,pb⟩ := abs_le.mp hp
  obtain ⟨ra,rb⟩ := abs_le.mp hr
  rw [abs_le,abs_le]
  rcases le_total z (Z i F t) with hw | hw
  · have hd := kAt_anti hf hz hw
    rw [pressure hf] at hd
    have hm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hw)
    constructor <;> constructor <;> linarith only [hd,h,hw,ra,rb,pa,pb,hm,hl,he]
  · have hd := kAt_anti hf (Z_pos _ _ _) hw
    rw [pressure hf] at hd
    have hm := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hw)
    constructor <;> constructor <;> linarith only [hd,h,hw,ra,rb,pa,pb,hm,hl,he]

private theorem mult {a b c d : ℝ} (ha : |a| ≤ b) (hc : |c| ≤ d) : |a*c| ≤ b*d := by
  rw [abs_mul]
  exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem H_size (i : Bool) (hz : |z| ≤ 2) : |H i z| ≤ 120000 := by
  rw [H_eq,Chart.m_eq]
  have ha := mult (by norm_num : |(2789:ℝ)-1| ≤ 2788) (a_size i)
  have hb := mult (mult (by norm_num : |(2789:ℝ)| ≤ 2789) (b_size i)) hz
  have hc := mult (mult (by norm_num : |(2789:ℝ)+3/2| ≤ 2791) (c_size i))
    (show |z^2| ≤ 4 by rw [abs_pow]; nlinarith only [hz,abs_nonneg z])
  rw [abs_le] at ha hb hc ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

theorem H_diff (i : Bool) (hz : |z| ≤ 2) (ht : |t| ≤ 2) (he : |z-t| ≤ e) :
    |H i z - H i t| ≤ 100000*e := by
  rw [show H i z - H i t = (2789*b i + (2789+3/2)*c i*(z+t))*(z-t) by
    rw [H_eq,H_eq,Chart.m_eq];ring]
  have hb := mult (by norm_num : |(2789:ℝ)| ≤ 2789) (b_size i)
  have hc := mult (mult (by norm_num : |(2789:ℝ)+3/2| ≤ 2791) (c_size i))
    ((abs_add_le _ _).trans (add_le_add hz ht))
  exact mult ((abs_add_le _ _).trans (by linarith only [hb,hc])) he

def den (i : Bool) (z p : ℝ) := z*(C i*z+2789*p)

theorem den_floor (i : Bool) (hz : 3/100 ≤ z) (hp : 0 ≤ p) : 1/2000 ≤ den i z p := by
  have hu := mul_le_mul (size_C i).1 hz (by norm_num) (C_pos i).le
  unfold den
  nlinarith only [hu,hp,hz]

theorem den_diff (i : Bool) {k : ℝ} (hz : |z| ≤ 2) (hp : |p| ≤ 2) (ht : |t| ≤ 2)
    (hz' : |z-t| ≤ e) (hp' : |p-k| ≤ e) : |den i z p - den i t k| ≤ 12000*e := by
  rw [show den i z p - den i t k = (C i*(z+t)+2789*p)*(z-t)+2789*t*(p-k) by
    unfold den;ring]
  have hd : |C i| ≤ 11 := by rw [abs_of_pos (C_pos i)];exact (size_C i).2
  have hm : |(2789:ℝ)| ≤ 2789 := by norm_num
  have ha := mult ((abs_add_le _ _).trans (add_le_add
    (mult hd ((abs_add_le _ _).trans (add_le_add hz ht))) (mult hm hp))) hz'
  have hb := mult (mult hm ht) hp'
  apply (abs_add_le _ _).trans
  linarith only [ha,hb,(abs_nonneg _).trans hz']

def maxI (r : Bool) : ℝ := if r then 100 else 100000
def minZ (r : Bool) : ℝ := if r then 7/10 else 1/25
def slopeFac (r : Bool) : ℝ := if r then 10^7 else 10^13

theorem floor_minZ (r : Bool) : 1/25 ≤ minZ r := by cases r <;> norm_num [minZ]

/-- The two coordinates need not be monotone and may pass through zero. -/
theorem integrand (i r : Bool) (hz : z ∈ Icc (minZ r) (3/2)) (hp : |p| ≤ 2)
    (he : e ≤ 1/100) (hu : |u| ≤ 2) (hv : |I| ≤ maxI r)
    (hh : |z-Z i F t| ≤ e ∧ |p-k i F t| ≤ e)
    (hr : |den i z p*I - H i z*u| ≤ 10^6*e) :
    |A i F t * u-I| ≤ slopeFac r*e := by
  have ep := (abs_nonneg _).trans hh.1
  have ht : 3/100 ≤ Z i F t := by linarith only [floor_minZ r,hz.1,(abs_le.mp hh.1).2,he]
  have hd := den_floor i ht (k_pos i F t).le
  have hk : 0 < den i (Z i F t) (k i F t) := by linarith only [hd]
  have dz : |z| ≤ 2 := by rw [abs_le];constructor <;> linarith only [floor_minZ r,hz.1,hz.2]
  have dt : |Z i F t| ≤ 2 := by
    rw [abs_of_pos (Z_pos _ _ _)]
    linarith only [hz.2,(abs_le.mp hh.1).1,he]
  have hd' := mult (den_diff i dz hp dt hh.1 hh.2) hv
  have hh' := mult (H_diff i dz dt hh.1) hu
  have hkey : |H i (Z i F t)*u-I*den i (Z i F t) (k i F t)| ≤ (1200000+12000*maxI r)*e := by
    rw [abs_le] at hr hd' hh' ⊢
    constructor <;> linarith only [hr.1,hr.2,hd'.1,hd'.2,hh'.1,hh'.2,ep]
  rw [A,Chart.m_eq,←den,div_mul_eq_mul_div,div_sub' hk.ne',abs_div,abs_of_pos hk,div_le_iff₀ hk]
  rw [mul_comm (den i _ _) I]
  cases r
  · change _ ≤ 10^13*e*den i (Z i F t) (k i F t)
    change _ ≤ (1200000+12000*100000)*e at hkey
    linarith only [hkey,mul_le_mul_of_nonneg_left hd ep,ep]
  · have hz' : 7/10 ≤ z := hz.1
    have ha : 1/2 ≤ Z i F t := by linarith only [hz',(abs_le.mp hh.1).2,he]
    have hc := mul_le_mul (size_C i).1 ha (by norm_num) (C_pos i).le
    have hq : 1/4 ≤ den i (Z i F t) (k i F t) := by
      unfold den;nlinarith only [ha,hc,k_pos i F t]
    change _ ≤ 10^7*e*den i (Z i F t) (k i F t)
    change _ ≤ (1200000+12000*100)*e at hkey
    linarith only [hkey,mul_le_mul_of_nonneg_left hq ep,ep]

end
end Low77.Arc
