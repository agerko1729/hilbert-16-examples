import Quartic77.Upper.Chord.Bernstein
import Quartic77.Upper.Chord.Small

/-! # Bounds across the gaps on the first chord scale -/
namespace Quartic77.Chord.Exact
open Tangency Set
noncomputable section
set_option exponentiation.threshold 512
variable {x y : ℝ}

def excess (sg : Bool) (k : ℤ) :=
  Row.plus (Row.scale (IntPoly.direction sg*dn*10^6) hNum) [-(hDen*k*10^18)]

theorem excess_read {a b k : ℤ} {sg : Bool} (hc : Ray.check a b 200 (excess sg k))
    (hl : (a:ℝ)/4200 ≤ x) (hr : x ≤ (b:ℝ)/4200) :
    (k:ℝ)/10^6 ≤ (IntPoly.direction sg:ℝ)*shape true x := by
  have h := hc.holds (x:=21*x) (by push_cast;linarith only [hl]) (by push_cast;linarith only [hr])
  rw [excess,Row.plus_eval,Row.scale_eval,IntPoly.eval,IntPoly.eval] at h
  have hp : 0 < (hDen:ℝ) := by norm_num [hDen]
  simp only [shape,if_true,Tangency.inner,period,dm,←mul_div_assoc]
  apply (le_div_iff₀ hp).mpr
  push_cast at h
  linarith only [h]

theorem extra_error (hl : 4094/4200 ≤ x) (hu : x ≤ 4410/4200) :
    |scaled true x - shape true x| ≤ 76000 := by
  let a : ℝ := 4094/4200
  let f : ℝ → ℝ := fun t => scaled true t-shape true t
  change |f x| ≤ 76000
  have hm := Size.middle.value_error (z:=a) (by norm_num [Size.H,Size.X,Size.n,a])
  have hz : |f a| ≤ 1 := hm.trans (by norm_num [Size.tol])
  rcases eq_or_lt_of_le hl with he|he
  · rw [←he]; exact hz.trans (by norm_num)
  let d : ℝ → ℝ := fun t => deriv (scaled true) t-deriv (shape true) t
  have hp (t : ℝ) (h : t ∈ Icc a x) : t ∈ Ioc 0 Size.last.H := by
    have hh : 4410/4200 ≤ Size.last.H := by norm_num [Size.H,Size.X,Size.n]
    exact ⟨lt_of_lt_of_le (by norm_num [a]) h.1,(h.2.trans hu).trans hh⟩
  have hd (t : ℝ) (h : t ∈ Icc a x) : HasDerivAt f (d t) t :=
    ((scaled_deriv (Size.last.in_band (hp t h))).differentiableAt.hasDerivAt).sub
      (shape_deriv true t).differentiableAt.hasDerivAt
  obtain ⟨t,ht,hs⟩ := exists_hasDerivAt_eq_slope f d (show a < x from he)
    (fun t h => (hd t h).continuousAt.continuousWithinAt)
    (fun t h => hd t (Ioo_subset_Icc_self h))
  have hw : |d t| ≤ 10^6 := Size.last.deriv_error (hp _ (Ioo_subset_Icc_self ht))
  have hv : 0 < x-a := sub_pos.mpr he
  rw [eq_div_iff hv.ne'] at hs
  have ha := mul_le_mul_of_nonneg_right hw hv.le
  rw [←abs_of_pos hv,←abs_mul,hs,abs_of_pos hv] at ha
  have hg : (10:ℝ)^6*(x-a) ≤ 75999 := by unfold a; linarith only [hu]
  have hj : |f x| - |f a| ≤ 75999 := (abs_sub_abs_le_abs_sub (f x) (f a)).trans (ha.trans hg)
  linarith only [hj,hz]

inductive Step | one | two | bridge | three
namespace Step

def lower : Step → ℤ
  | .bridge => 4094
  | _ => 105
def upper : Step → ℤ
  | .one => 1932
  | .two => 4116
  | .bridge => 4410
  | .three => 13860
def margin : Step → ℤ
  | .one => 1
  | .two => 100000
  | .bridge => 80000000000
  | .three => 6000000000000

theorem uniform (i : Step) (hl : (i.lower:ℝ)/4200 ≤ x) (hu : x ≤ (i.upper:ℝ)/4200) :
    |scaled true x - shape true x| ≤ (i.margin:ℝ)/10^6 - 1/10^7 := by
  cases i
  case bridge =>
    norm_num [lower,upper] at hl hu
    have h := extra_error (x:=x) (by linarith only [hl]) (by linarith only [hu])
    exact h.trans (by norm_num [margin])
  case one =>
    have h : x ∈ Ioc 0 Size.first.H := by
      norm_num [lower,upper] at hl hu
      norm_num [Size.H,Size.X,Size.n]
      constructor <;> linarith only [hl,hu]
    exact (Size.first.value_error h).trans (by norm_num [margin,Size.tol])
  case two =>
    have h : x ∈ Ioc 0 Size.middle.H := by
      norm_num [lower,upper] at hl hu
      norm_num [Size.H,Size.X,Size.n]
      constructor <;> linarith only [hl,hu]
    exact (Size.middle.value_error h).trans (by norm_num [margin,Size.tol])
  case three =>
    have h : x ∈ Ioc 0 Size.last.H := by
      norm_num [lower,upper] at hl hu
      norm_num [Size.H,Size.X,Size.n]
      constructor <;> linarith only [hl,hu]
    exact (Size.last.value_error h).trans (by norm_num [margin,Size.tol])

def ok (i : Step) (a b : ℤ) (sg : Bool) : Prop :=
  i.lower ≤ a ∧ b ≤ i.upper ∧ Ray.check a b 200 (excess sg i.margin)
  deriving Decidable

theorem read {i : Step} {a b : ℤ} {sg : Bool} (hc : i.ok a b sg)
    (hl : (a:ℝ)/4200 ≤ x) (hr : x ≤ (b:ℝ)/4200) :
    1/10^7 ≤ (IntPoly.direction sg:ℝ)*scaled true x := by
  have ha : (i.lower:ℝ) ≤ a := by exact_mod_cast hc.1
  have hb : (b:ℝ) ≤ i.upper := by exact_mod_cast hc.2.1
  have h := abs_le.mp (i.uniform (x:=x) (by linarith only [ha,hl]) (by linarith only [hr,hb]))
  have hs := excess_read hc.2.2 hl hr
  cases sg <;> simp only [IntPoly.direction,Bool.false_eq_true,↓reduceIte,Int.cast_neg,
    Int.cast_one,one_mul,neg_one_mul] at hs ⊢ <;> linarith only [h.1,h.2,hs]

end Step

theorem scaled_bound {i : Bool} (hx : 0 < x) (h : 1/10^7 ≤ |scaled i x|) :
    1/10^410 < |Center77.Nominal.test (energy i x)| := by
  have he : 0 < energy i x := sq_pos_of_pos (mul_pos (speed_pos i) hx)
  rw [scaled,test_pos he,abs_mul,abs_of_pos (factor_pos i)] at h
  cases i <;> simp only [factor,Bool.false_eq_true,↓reduceIte] at h <;> linarith only [h]

end
end Quartic77.Chord.Exact
