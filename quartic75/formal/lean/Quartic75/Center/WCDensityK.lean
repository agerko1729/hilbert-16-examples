import Quartic75.Center.WCDensityBase
import Quartic75.Center.WCWallContact

/-!
# Relative ODE error across adjacent panels

In the ratio of the candidate to the exact solution, the linear
term of the equation cancels. The error carried by the endpoint
marker therefore increases additively with the number of panels.
-/
namespace WideChord
open Quartic75 Set
noncomputable section
set_option autoImplicit false

local notation "J" => Icc (-1:ℝ) 1
variable {l r b z ki kf t : ℝ} {pk pu pw pr : ℝ → ℝ}

def carry (b z v : ℝ) := |v / k z b - 1|

private theorem klower (hz : z ∈ span) (hb : b ∈ right) : 1/1000 ≤ k z b := by
  linarith only [(k_bounds hz hb).1]

private theorem kupper (hz : z ∈ span) (hb : b ∈ right) : k z b ≤ 10 := by
  linarith only [(k_bounds hz hb).2]

private theorem divide {x y c e : ℝ} (he : 0 < e) (hy : e ≤ y) (hx : |x| ≤ c) :
    |x/y| ≤ c/e := by
  rw [abs_div, abs_of_pos (he.trans_le hy)]
  exact div_le_div₀ ((abs_nonneg x).trans hx) hx he hy

private theorem marker_error {x y : ℝ} (hz : z ∈ span) (hb : b ∈ right)
    (he : |x-y| ≤ tol) : carry b z x ≤ carry b z y + 10^3*tol := by
  have hp : |x/k z b - y/k z b| ≤ 10^3*tol := by
    rw [← sub_div]
    exact (divide (by norm_num) (klower hz hb) he).trans_eq (by ring)
  unfold carry
  linarith only [hp, abs_sub_le (x/k z b) (y/k z b) 1]

theorem carry_abs {v : ℝ} (hz : z ∈ span) (hb : b ∈ right) :
    |v - k z b| ≤ 10*carry b z v := by
  have hp : 0 < k z b := Real.exp_pos _
  have he : v - k z b = k z b * (v / k z b - 1) := by field_simp
  rw [he, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (kupper hz hb) (abs_nonneg _)

namespace ArcPanel

theorem ratio_error (p : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) (ht : t ∈ J) :
    carry b (X l r t) (pk t) ≤ carry b l ki + 3*10^4*tol := by
  let Z := X l r
  let V := fun s => pk s / k (Z s) b
  let E := fun s => (Z s * deriv pk s + Chart.m * d l r * pk s) / (Z s * k (Z s) b)
  have hx (s : ℝ) (hs : s ∈ J) : Z s ∈ span :=
    ordConnected_Ioo.out hl hr (X_mem p.le hs)
  have hz (s : ℝ) (hs : s ∈ J) : 1/10 ≤ Z s := by linarith only [(hx s hs).1]
  have hk (s : ℝ) : 0 < k (Z s) b := Real.exp_pos _
  have hd (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt V (E s) J s := by
    have hn : Z s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hz s hs))
    have hu : HasDerivAt Z (d l r) s := MidChord.X_der l r s
    have he : HasDerivAt (fun v => k (Z v) b)
        (k (Z s) b * (Chart.m * (-(d l r / Z s)))) s :=
      (((hu.log hn).const_sub (f b)).const_mul Chart.m).exp
    apply HasDerivAt.hasDerivWithinAt
    apply ((p.dk s).hasDerivAt.div he (hk s).ne').congr_deriv
    have hh := (hk s).ne'
    dsimp only [E]
    field_simp
    ring
  have hg (s : ℝ) (hs : s ∈ J) : ‖E s‖ ≤ 10^4*tol := by
    have hp := hz s hs
    have hv := klower (hx s hs) hb
    have h := mul_le_mul hp hv (by norm_num) (le_trans (by norm_num) hp)
    change |E s| ≤ _
    exact (divide (by norm_num) h (p.ode s hs)).trans_eq (by ring)
  have hm : (-1:ℝ) ∈ J := by norm_num
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hg (convex_Icc _ _) hm ht
  simp only [Real.norm_eq_abs] at hv
  have hu : |t-(-1)| ≤ 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  have hF := hv.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) tol_pos.le))
  have he : |V (-1) - 1| ≤ carry b l ki + 10^3*tol := by
    dsimp only [V,Z]
    rw [MidChord.X_left]
    exact marker_error hl hb p.ini
  change |V t - 1| ≤ _
  linarith only [abs_sub_le (V t) (V (-1)) 1, hF, he, tol_pos]

theorem carry_step (p : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) :
    carry b r kf ≤ carry b l ki + 10^5*tol := by
  have hv := p.ratio_error hb hl hr (show (1:ℝ) ∈ J by norm_num)
  rw [MidChord.X_right] at hv
  have hm := marker_error hr hb (show |kf - pk 1| ≤ tol by rw [abs_sub_comm]; exact p.term)
  linarith only [hv, hm, tol_pos]

theorem k_error (p : ArcPanel l r ki kf pk pu pw pr) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) (ht : t ∈ J) (hi : carry b l ki ≤ 10^7*tol) :
    |pk t - k (X l r t) b| ≤ 10^9*tol := by
  have hx : X l r t ∈ span := ordConnected_Ioo.out hl hr (X_mem p.le ht)
  have he := carry_abs (v:=pk t) hx hb
  linarith only [he, p.ratio_error hb hl hr ht, hi, tol_pos]

end ArcPanel

theorem ASum.carry_bound {n : ℕ} {v : ℝ} (p : ASum n l r ki kf v) (hb : b ∈ right)
    (hl : l ∈ span) (hr : r ∈ span) :
    carry b r kf ≤ carry b l ki + (n:ℝ)*(10^5*tol) := by
  induction p with
  | one p => simpa only [Nat.cast_one, one_mul] using p.carry_step hb hl hr
  | add p q ih ih' =>
    have hm := ordConnected_Ioo.out hl hr ⟨p.le, q.le⟩
    rw [Nat.cast_add, add_mul]
    linarith only [ih hl hm, ih' hm hr]

#print axioms ASum.carry_bound

end
end WideChord
