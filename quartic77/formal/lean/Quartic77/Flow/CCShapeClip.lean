import Quartic77.Flow.CCData
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Removing the logarithmic cutoff in the central height band

The clipped K logarithm on the band is at least −97650. This gives
a strict margin in K even after passing to a nearby wall ordinate.
-/
namespace Center77.Shape
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false

theorem T_floor : -(1/2:ℝ) ≤ Chart.T := by
  have h₁ := Quartic77.Fixed.Dyadic.Contact.xi_Q.1
  have h₂ := Quartic77.Fixed.Dyadic.Contact.xi_K.1
  have hq : 0 < Quartic77.Fixed.Dyadic.Contact.Q xi := by linarith only [h₁]
  have hk : 0 < Quartic77.Fixed.Dyadic.Contact.K xi := by linarith only [h₂]
  have hq' : (Quartic77.Fixed.Dyadic.Contact.Q xi)⁻¹ ≤ 5/4 := by
    rw [← one_div,div_le_iff₀ hq]; linarith only [h₁]
  have hk' : (Quartic77.Fixed.Dyadic.Contact.K xi)⁻¹ ≤ 10 := by
    rw [← one_div,div_le_iff₀ hk]; linarith only [h₂]
  have hh : -(1/4:ℝ) ≤ Real.log (Quartic77.Fixed.Dyadic.Contact.K xi)/Chart.m := by
    rw [le_div_iff₀ Chart.m_pos]
    linarith only [hk',Chart.m_bounds.1,Real.one_sub_inv_le_log_of_pos hk]
  linarith only [hq',hh,Quartic77.Fixed.Dyadic.Contact.xi_height,Real.one_sub_inv_le_log_of_pos hq]

private theorem log_G : 100000 ≤ Real.log G := by
  have h : 2 ≤ Real.log 10 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  rw [G,Real.log_pow,Nat.cast_ofNat]
  linarith only [h]

private theorem floor_log {l : ℝ} (h : -35 ≤ Real.log (max (1/G^2) l)/Chart.m) :
    100/G ≤ l := by
  have hk : 0 < max (1/G^2) l :=
    lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ _)
  have he : Real.log (100/G) ≤ Real.log (max (1/G^2) l) := by
    rw [Real.log_div (by norm_num) G_pos.ne']
    linarith only [log_G,Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num),
      Chart.m_bounds.2,(le_div_iff₀ Chart.m_pos).mp h]
  have h₁ := (Real.log_le_log_iff (div_pos (by norm_num) G_pos) hk).mp he
  have h₂ : 1/G^2 < 100/G := by
    apply (div_lt_div_iff₀ (pow_pos G_pos _) G_pos).2
    nlinarith only [G_ten]
  exact (le_max_iff.mp h₁).resolve_left h₂.not_ge

theorem unclip_K {q l s : ℝ} (hq : q ≤ 1) (hs : |s| ≤ 1/(2*G))
    (h : -35 ≤ Real.log (max (1/1000) q) + Real.log (max (1/G^2) (l+s))/Chart.m) :
    99/G ≤ l := by
  have hh := Real.log_nonpos (show 0 ≤ max (1/1000:ℝ) q by positivity)
    (max_le (by norm_num) hq)
  have h₁ := floor_log (l := l+s) (by linarith only [h,hh])
  have h₂ : s ≤ 1/G := (le_of_abs_le hs).trans
    (one_div_le_one_div_of_le G_pos (by linarith only [G_pos]))
  calc
    99/G = 100/G - 1/G := by ring
    _ ≤ l := by linarith only [h₁,h₂]

private theorem K_pair {x y z : ℝ} (hx : |x| ≤ 10) (hy : |y| ≤ 1000)
    (hz : |z| ≤ 1000) (h : |y-z| ≤ tiny) : |Chart.K x y - Chart.K x z| ≤ 1/G := by
  have he := tiny_pos.le
  have xx := Cap75.PairBound.equal he hx
  have yy : PairBound tiny 1000 y z := ⟨hy,hz,by linarith only [h,he]⟩
  have c := Cap75.PairBound.equal he (show |(Data.c:ℝ)| ≤ 1 by exact_mod_cast Data.c_size)
  have e := Cap75.PairBound.equal he (show |(Data.e:ℝ)| ≤ 1 by exact_mod_cast Data.e_size)
  have p := Cap75.PairBound.equal he (show |(Data.p:ℝ)| ≤ 13 by exact_mod_cast Data.p_size)
  have q := Cap75.PairBound.equal he (show |(Data.q:ℝ)| ≤ 13 by exact_mod_cast Data.q_size)
  have a := Cap75.PairBound.equal he (show |(1:ℝ)| ≤ 1 by norm_num)
  have u := (c.mul xx).sub (e.mul yy)
  have w := (e.mul xx).add (c.mul yy)
  have k := (a.sub (p.mul (u.mul u))).sub (q.mul (w.mul w))
  have kk : PairBound tiny (10^10) (Chart.K x y) (Chart.K x z) := by
    unfold Chart.K Aux.K
    simp only [pow_two]
    exact k.mono he (by norm_num)
  refine kk.close.trans ((mul_le_mul_of_nonneg_right (G_ge 10 (by decide)) he).trans ?_)
  simpa only [pow_one] using suppressed (m:=1) (n:=1) (by decide)

theorem tile_margin {j : Bool} {X t v : ℝ} (hx : |X| ≤ 7) (ht : |t| ≤ 500)
    (hv : |v| ≤ 500) (hvt : |t-v| ≤ tiny)
    (h : 99/G ≤ Chart.K (point j X t).1 (point j X t).2) :
    50/G ≤ Chart.K (point j X v).1 (point j X v).2 := by
  have hi := Quartic77.Fixed.Dyadic.ChordForm.xi_range
  have hd := Chart.d_bounds
  have h₁ : |(point j X t).1| ≤ 10 := by
    change |Quartic77.Fixed.Dyadic.Contact.xi+X| ≤ 10
    rw [abs_le]
    constructor <;> linarith only [hi.1,hi.2,(abs_le.mp hx).1,(abs_le.mp hx).2]
  have h₂ (u : ℝ) (hu : |u| ≤ 500) : |(point j X u).2| ≤ 1000 := by
    change |-(Data.d:ℝ) + sgn j*u| ≤ 1000
    cases j <;> simp only [sgn,Bool.false_eq_true,if_false,if_true,abs_le] <;>
      constructor <;> linarith only [hd.1,hd.2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have h₃ : |(point j X t).2-(point j X v).2| ≤ tiny := by
    change |(-(Data.d:ℝ)+sgn j*t) - (-(Data.d:ℝ)+sgn j*v)| ≤ tiny
    rw [add_sub_add_left_eq_sub, ← mul_sub,abs_mul,show |sgn j|=1 by cases j <;> norm_num [sgn],
      one_mul]
    exact hvt
  have hh := le_of_abs_le (K_pair h₁ (h₂ _ ht) (h₂ _ hv) h₃)
  rw [show (point j X v).1 = (point j X t).1 from rfl]
  calc
    50/G ≤ 98/G := div_le_div_of_nonneg_right (by norm_num) G_pos.le
    _ = 99/G - 1/G := by ring
    _ ≤ _ := by linarith only [h,hh]

end
end Center77.Shape
