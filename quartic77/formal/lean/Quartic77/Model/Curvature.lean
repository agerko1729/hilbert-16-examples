import Quartic77.Model.Geometry

/-! # A quadratic approximation to the contact height -/
namespace Quartic77.Chord
open Fixed Fixed.Dyadic Set

set_option exponentiation.threshold 512

def kn : ℤ := 953849486308359454
noncomputable def κ : ℝ := (kn:ℝ)/10^18
theorem κ_range : 9/10 < κ ∧ κ < 24/25 := by norm_num [κ,kn]
theorem κ_pos : 0 < κ := by linarith only [κ_range.1]

def curvature : Box :=
  (Box.times (kn^2) (Word.Rx.boxes Proposal.boxes)).plus
  (Box.times (5578*10^36)
    ((Word.D.boxes Proposal.boxes).prod (Box.ofData [[0,10^372]])))

def first : Bi → List ℤ
  | [] => []
  | a :: _ => a

theorem on_wall (p : Bi) (u : ℝ) :
    Bi.eval p u 0 = Tangency.IntPoly.eval (first p) u := by
  cases p <;> simp [Bi.eval,first,Tangency.IntPoly.eval]

private theorem inner_table : Row.weight (10^7) (first curvature.data) + curvature.err ≤
    300*10^386 := by decide +kernel
private theorem outer_table : Row.weight 1 (first curvature.data) + curvature.err ≤
    300*10^400 := by decide +kernel

def rowD (short : Bool) : ℤ := if short then 10^7 else 1
noncomputable def rad (short : Bool) : ℝ := if short then 1/10^15 else 1/10^8
noncomputable def Yrad (short : Bool) : ℝ := if short then 1/10^29 else 1/10^15

variable {i : Bool} {x y : ℝ}

theorem rad_pos (i : Bool) : 0 < rad i := by cases i <;> norm_num [rad]
theorem rad_small (i : Bool) : rad i ≤ 1/10^8 := by cases i <;> norm_num [rad]
theorem rad2 (i : Bool) : Yrad i = 10*(rad i)^2 := by cases i <;> norm_num [Yrad,rad]
theorem rowD_pos (i : Bool) : 0 < rowD i := by cases i <;> norm_num [rowD]

theorem urad (h : |x-ξ| ≤ rad i) : |u x| ≤ 1/(rowD i:ℝ) := by
  change |10^8*(x-ξ)| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^8)]
  cases i <;> norm_num [rad,rowD] at h ⊢ <;> linarith only [h]

def Patch (i : Bool) (x y : ℝ) := |x-ξ| ≤ rad i ∧ |y-wall| ≤ Yrad i

theorem Patch.near (h : Patch i x y) : Near x y := by
  constructor
  · exact (urad h.1).trans (by cases i <;> norm_num [rowD])
  · have he := h.2
    have hy : y+(Input.d:ℝ) = y-wall := by change _ = y-(-(Input.d:ℝ)); ring
    rw [v,hy,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^15)]
    cases i <;> norm_num [Yrad] at he ⊢ <;> linarith only [he]

theorem Patch.inner (h : Patch true x y) : Inner x y := by
  constructor
  · simpa only [rowD,↓reduceIte,Int.cast_pow,Int.cast_ofNat] using urad h.1
  · have he := h.2
    have hy : y+(Input.d:ℝ) = y-wall := by change _ = y-(-(Input.d:ℝ)); ring
    rw [v,hy,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^15)]
    norm_num [Yrad] at he ⊢
    linarith only [he]

theorem patch_wall (h : |x-ξ| ≤ rad i) : Patch i x wall :=
  ⟨h, by rw [sub_self,abs_zero,rad2]; positivity⟩

theorem curvature_ok (h : Near x wall) :
    curvature.Within (u x) 0
      (10^36*(κ^2*Rx x wall+5578*D x wall*(x-ξ))) := by
  have e (w : Word) := Word.sound h.1 h.2 (inputs_ok x wall) w
  have hk := Box.ofData_ok [[0,10^372]] (u x) (v wall)
  have ht : Bi.eval [[0,10^372]] (u x) (v wall)/(M:ℝ) = x-ξ := by
    simp only [Bi.eval,Tangency.IntPoly.eval,Int.cast_zero,Int.cast_pow,Int.cast_ofNat,
      Mval,u,ξ,Contact.xi]
    ring
  rw [ht] at hk
  have hd := ((e .Rx).times (kn^2)).plus (((e .D).prod hk h.1 h.2).times (5578*10^36))
  change curvature.Within _ _ ((↑(kn^2):ℝ)*Rx x wall +
    (↑(5578*10^36:ℤ):ℝ)*(real Word.D x wall*(x-ξ))) at hd
  rw [wordD,v_wall] at hd
  convert hd using 1
  unfold κ
  push_cast
  ring

theorem wall_slope (h : |x-ξ| ≤ rad i) :
    |κ^2*Fx x wall + 2*(x-ξ)| ≤ (rad i)^2 := by
  have hd := (patch_wall h).near
  have hc := curvature_ok hd
  rw [Box.Within,on_wall] at hc
  have hs := Row.weight_bound (first curvature.data) (rowD i) (rowD_pos i) (urad h)
  have hb : (↑(Row.weight (rowD i) (first curvature.data)+curvature.err):ℝ) ≤
      300 * 10^416 * (rad i)^2 := by
    cases i
    · have e : (↑(Row.weight 1 (first curvature.data)+curvature.err):ℝ) ≤ 300*10^400 :=
        mod_cast outer_table
      simp only [rowD,rad,Bool.false_eq_true,↓reduceIte]
      convert e using 1; norm_num
    · have e : (↑(Row.weight (10^7) (first curvature.data)+curvature.err):ℝ) ≤ 300*10^386 :=
        mod_cast inner_table
      simp only [rowD,rad,↓reduceIte]
      convert e using 1; norm_num
  rw [Int.cast_add] at hb
  have hd' := hd.chart.2.2.1
  have hn : D x wall ≠ 0 := ne_of_gt (by linarith)
  let V := κ^2*Fx x wall + 2*(x-ξ)
  have he : 10^36 * (κ^2*Rx x wall+5578*D x wall*(x-ξ)) =
      10^36*(2789*D x wall)*V := by
    unfold V Fx; field_simp; ring
  rw [he,Mval] at hc
  have hb' : |10^380 * (10^36*(2789*D x wall)*V)| ≤ 300*10^416 * (rad i)^2 :=
    (by
      have he := abs_sub_abs_le_abs_sub (10^380 * (10^36*(2789*D x wall)*V))
        (Tangency.IntPoly.eval (first curvature.data) (u x))
      rw [abs_sub_comm] at he
      linarith only [hs,hb,he,hc])
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<10^380),
    abs_of_pos (by positivity : 0 < 10^36*(2789*D x wall))] at hb'
  change |V| ≤ _
  have hg := mul_le_mul_of_nonneg_right hd'.le (abs_nonneg V)
  linarith only [hb',hg,abs_nonneg V]

end Quartic77.Chord
