import Quartic77.Upper.Full.BroadRows
import Quartic77.Full.FOField

/-! Reuse of the field's existing dyadic enclosures. -/
namespace Whole77.Bivariate
open MidChord.Poly
set_option autoImplicit false

theorem recover {x : ℝ} {v : ℤ}
    (h : Full77.Packed.Model.Fits 0 (Full77.Packed.Model.literal v 1) x) :
    |(Full77.Level.S:ℝ)*x-v| ≤ 1 := by
  obtain ⟨p,h⟩ := h
  have hl : p.length ≤ 1 := h.len
  have he : ev p 0 = v := by
    have hh : atZ p Full77.Packed.B=v := h.code
    cases p with
    | nil => simp only [atZ] at hh;rw [ev,←hh,Int.cast_zero]
    | cons c p =>
      rw [List.length_cons] at hl
      have hp : p=[] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hp,atZ,atZ,mul_zero,add_zero] at hh
      rw [ev,zero_mul,add_zero,hh]
  have he' := h.err
  rw [he,show (Full77.Packed.Model.literal v 1).err=1 from rfl,Int.cast_one] at he'
  exact he'

namespace Grid
def lookup (l : Layout) (v : ℤ) := lit l (Full77.Pack.digit (2240-l.bits) v) 2
def rat (l : Layout) (q : ℚ) := lit l (l.S*q.num/q.den) 1

noncomputable section
variable {l : Layout} {a : At l} {x : ℝ} {v : ℤ}

theorem Fits.real {v e : ℤ} (hx : |(l.S:ℝ)*x-v| ≤ e) : Fits a (Grid.lit l v e) x := by
  apply Fits.lit
  rw [←Complex.ofReal_intCast,←Complex.ofReal_mul,←Complex.ofReal_intCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hx

theorem Fits.lookup (he : l.bits ≤ 2240)
    (h : Full77.Packed.Model.Fits 0 (Full77.Packed.Model.literal v 1) x) : Fits a (lookup l v) x := by
  let k := 2240-l.bits
  let z := Full77.Pack.unit k
  have hp : 0 < z := Full77.Pack.unit_pos _
  have hz : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hm : (l.S:ℝ)*z=Full77.Level.S := by
    have hh : l.S*z=Full77.Level.S := by
      rw [Layout.S,show z=Full77.Pack.unit k from rfl,←Full77.Pack.unit_add,
        show l.bits+k=2240 by unfold k;omega]
    exact_mod_cast hh
  have hv : |v-Full77.Pack.digit k v*z| ≤ z := (Full77.Pack.digit_error k v).trans (by change z/2≤z;omega)
  have hr : |(v:ℝ)-(Full77.Pack.digit k v:ℝ)*z| ≤ z := by exact_mod_cast hv
  apply Fits.real
  change |(l.S:ℝ)*x-(Full77.Pack.digit k v:ℝ)| ≤ (2:ℤ)
  rw [Int.cast_ofNat]
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr hp : (0:ℝ) < z)
  rw [←abs_of_pos (Int.cast_pos.mpr hp : (0:ℝ)<z),←abs_mul,abs_of_pos (Int.cast_pos.mpr hp : (0:ℝ)<z),
    sub_mul,mul_right_comm (l.S:ℝ),hm]
  exact (abs_sub_le _ (v:ℝ) _).trans (by linarith only [hr,hz,recover h])
theorem Fits.rat (q : ℚ) : Fits a (rat l q) ((q:ℝ):ℂ) := by
  apply Fits.real
  have hh := MidChord.Poly.round_one (l.S*q.num) (q.den:ℤ) (by exact_mod_cast q.den_pos)
  rw [Rat.cast_def,Int.cast_one,←mul_div_assoc]
  rw [Int.cast_mul,Int.cast_natCast] at hh
  exact hh
end
end Grid
end Whole77.Bivariate
