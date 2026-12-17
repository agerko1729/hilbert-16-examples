import Quartic77.Upper.Chord.ArcPanel
import Quartic77.Upper.Chord.ArcJoin

/-! # An interval around each exact contact on the coordinate axes -/
namespace Low77.Arc
open Set Turn Quartic77.Fixed
noncomputable section
variable {F s t d₀ : ℝ}

theorem walls (h : Good F) (j : Bool) : x j F ∈ Icc (-124/1000:ℝ) (933/1000) := by
  have ha := Fractions.distances (h.pos j).2
  constructor <;> linarith only [ha.1,ha.2,ep_left.1,ep_right.2]

theorem q_range (ht : t ∈ Icc (-124/1000:ℝ) (933/1000)) : Q t ∈ Icc (48/1000:ℝ) 1 := by
  have h := Bounds.intF (-124) 933 1000 (by norm_num) (x:=t) (by push_cast; exact ht)
  have hb := (Bounds.QF h).range 48 1200 1000 (by decide +kernel)
  push_cast at hb
  refine ⟨hb.1,?_⟩
  rw [Q_eq]
  linarith only [sq_nonneg (Data.d:ℝ),sq_nonneg t]

theorem coord_range (i : Bool) (ht : t ∈ Icc (-124/1000:ℝ) (933/1000)) : |X i t| ≤ 1 := by
  have h := Bounds.intF (-124) 933 1000 (by norm_num) (x:=t) (by push_cast; exact ht)
  have h₁ := (Bounds.XF true h).range (-1) 1 1 (by decide +kernel)
  have h₂ := (Bounds.XF false h).range (-1) 1 1 (by decide +kernel)
  push_cast at h₁ h₂
  rw [abs_le]
  cases i <;> constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem coord_lip (i : Bool) : |X i t - X i s| ≤ |t-s| := by
  let a := if i then (Data.c:ℝ) else Data.e
  have ha : |a| ≤ 1 := by
    have h := Chart.unit_rotation
    unfold a
    rw [abs_le]
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;> constructor <;>
      nlinarith only [h,sq_nonneg (Data.c:ℝ),sq_nonneg (Data.e:ℝ)]
  have h : X i t - X i s = a*(t-s) := by
    cases i <;> simp only [X,Quartic77.Fixed.Dyadic.ChordForm.wallU,Quartic77.Fixed.Dyadic.ChordForm.wallW,
      Aux.U,Aux.W,a,Bool.false_eq_true,↓reduceIte] <;> ring
  rw [h,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem d_size (i : Bool) : |d i| ≤ 11 := by
  have h₁ := size_C true
  have h₂ := size_C false
  cases i <;> simp only [C,d,Quartic77.Fixed.Dyadic.ChordForm.delta,Bool.false_eq_true,
    ↓reduceIte,abs_neg,abs_le] at h₁ h₂ ⊢ <;> constructor <;>
      linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem axis_tube (h : Good F) (i j : Bool) (ht : |t-X i (x j F)| ≤ 1/10000) :
    |Q (x j F)-Z i F t| ≤ 1/100 := by
  let u := x j F
  have hp : |K u-kAt F (Q u)| ≤ 0 := by rw [pressure_at h,sub_self,abs_zero]
  have hb := coord_range i (walls h j)
  have ha : |X i u+t| ≤ 3 := by
    have hv : |X i u| ≤ 1 := hb
    change |t-X i u| ≤ _ at ht
    rw [abs_le] at hv ht ⊢
    constructor <;> linarith only [hv.1,hv.2,ht.1,ht.2]
  have hc : |C i*Q u-K u-(C i-1+d i*t^2)| ≤ 1/100 := by
    rw [wall_conic,show C i-1+d i*(X i u)^2-(C i-1+d i*t^2) =
      -(d i*(X i u+t)*(t-X i u)) by ring,abs_neg,abs_mul,abs_mul]
    calc
      _ ≤ 11*3*(1/10000:ℝ) := mul_le_mul (mul_le_mul (d_size i) ha (abs_nonneg _) (by norm_num))
        ht (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  simpa only [add_zero] using (conic_tube h i (h.pos j).1 hp hc).1

def atSize (j : Bool) : ℝ := if j then 3*10^8 else 200000

theorem axis_size (h : Good F) (i j : Bool) (ht : |t-X i (x j F)| ≤ 1/10000) :
    |A i F t| ≤ atSize j := by
  have hq := q_range (walls h j)
  have hd := abs_le.mp (axis_tube h i j ht)
  have hl : 3/100 ≤ Z i F t := by linarith only [hq.1,hd.2]
  have hu : |Z i F t| ≤ 2 := by rw [abs_of_pos (Z_pos _ _ _)];linarith only [hq.2,hd.1]
  have he := den_floor i hl (k_pos i F t).le
  have hc : 0 < den i (Z i F t) (k i F t) := by linarith only [he]
  rw [A,Chart.m_eq,←den,abs_div,abs_of_pos hc,div_le_iff₀ hc]
  apply (H_size i hu).trans
  cases j
  · have hz := Bounds.intF (-124) 0 1000 (by norm_num) (x:=x false F) (by
      push_cast;exact ⟨(walls h false).1,by linarith only [h.left]⟩)
    have hb := (Bounds.QF hz).range 90 100 100 (by decide +kernel)
    push_cast at hb
    have hh : 8/10 ≤ Z i F t := by linarith only [hd.2,hb.1]
    have hm := mul_le_mul (size_C i).1 hh (by norm_num) (C_pos i).le
    change 120000 ≤ 200000 * den _ _ _
    unfold den
    nlinarith only [hh,hm,k_pos i F t]
  · change 120000 ≤ 3*10^8 * den _ _ _
    linarith only [he]

theorem endpoint (h : Good F) (i j : Bool) (ht : |t-X i (x j F)| ≤ d₀) (he : d₀ ≤ 1/10000) :
    |primitive i F t - primitive i F (X i (x j F))| ≤ atSize j*d₀ := by
  let u := X i (x j F)
  let J := Icc (u-1/10000) (u+1/10000)
  have hh (y : ℝ) : y ∈ J ↔ |y-u| ≤ 1/10000 := by
    rw [abs_le]; unfold J;constructor <;> intro hc <;>constructor <;> linarith only [hc.1,hc.2]
  have hd (y : ℝ) (_ : y ∈ J) : HasDerivWithinAt (primitive i F) (A i F y) J y :=
    (integral_der (As_cont i F) y).hasDerivWithinAt
  have ha (y : ℝ) (hy : y ∈ J) : ‖A i F y‖ ≤ atSize j := axis_size h i j ((hh _).mp hy)
  have ht' := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd ha
    ((hh u).mpr (by norm_num)) ((hh t).mpr (ht.trans he))
  exact ht'.trans (mul_le_mul_of_nonneg_left ht (by cases j <;> norm_num [atSize]))

end
end Low77.Arc
