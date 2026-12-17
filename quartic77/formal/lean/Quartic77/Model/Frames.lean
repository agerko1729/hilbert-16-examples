import Quartic77.Model.Normalized
import Quartic77.Return

/-! # Signed bounds in physical deficit coordinates -/
namespace Quartic77.Chord
open Center77.Nominal Set
noncomputable section
set_option exponentiation.threshold 512

theorem energy_lt (i : Bool) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    energy i x < energy i y :=
  pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hy (speed_pos i))
    (mul_pos (speed_pos i) hx).le (by decide)

structure Frame where
  short : Bool
  base : Tangency.Window
  tests : Tangency.Tests base (shape short)
  lo : 1/25 < base.left
  hi : base.right < 4
  fits : ∃ m : Size, m.short = short ∧ base.right ≤ m.H ∧ base.tol = m.tol

namespace Frame

variable (t : Frame) {z h : ℝ}

theorem positive : 0 < t.base.left := lt_trans (by norm_num) t.lo

def window : Return.Window :=
  ⟨energy t.short t.base.left, energy t.short t.base.right, energy_lt t.short t.positive t.tests.width⟩

theorem range : 2/10^37 < t.window.left ∧ t.window.right < 1/10000 := by
  have hl := energy_lt t.short (by norm_num) t.lo
  have hr := energy_lt t.short (t.positive.trans t.tests.width) t.hi
  refine ⟨lt_trans ?_ hl,lt_trans hr ?_⟩ <;> cases t.short <;> norm_num [energy,speed]

theorem cover (hh : h ∈ t.window.closed) :
    ∃ z ∈ Icc t.base.left t.base.right, energy t.short z = h := by
  exact intermediate_value_Icc t.tests.width.le
    (fun z _ => (energy_deriv t.short z).continuousAt.continuousWithinAt) hh

theorem tol_lower : 1/10^6 ≤ t.base.tol := by
  obtain ⟨m,_,_,he⟩ := t.fits
  rw [he]; cases m <;> norm_num [Size.tol]

theorem close (hz : z ∈ Icc t.base.left t.base.right) :
    energy t.short z ∈ band t.short ∧
    |scaled t.short z - shape t.short z| ≤ t.base.tol/2 ∧
    |deriv (scaled t.short) z - deriv (shape t.short) z| ≤ t.base.tol/2 := by
  obtain ⟨m,h1,h2,h3⟩ := t.fits
  rw [←h1,h3]
  have hr : z ∈ Ioc 0 m.H := ⟨t.positive.trans_le hz.1,hz.2.trans h2⟩
  exact ⟨m.in_band hr,m.value_error hr,(m.deriv_error hr).trans m.errors.2.2.1⟩

theorem scaled_eq (hz : z ∈ Icc t.base.left t.base.right) :
    scaled t.short z = factor t.short*test (energy t.short z) := by
  rw [scaled,test_pos (t.close hz).1.1]

theorem scaled_signs :
    t.base.dir * scaled t.short t.base.left < -t.base.tol/2 ∧
    t.base.tol/2 < t.base.dir * scaled t.short t.base.right := by
  have ha := abs_le.mp (t.close ⟨le_rfl,t.tests.width.le⟩).2.1
  have hb := abs_le.mp (t.close ⟨t.tests.width.le,le_rfl⟩).2.1
  have hl := t.tests.left
  have hr := t.tests.right
  rcases t.base.dir_cases with e|e <;> rw [e] at hl hr ⊢ <;> constructor <;>
    linarith only [ha.1,ha.2,hb.1,hb.2,hl,hr]

theorem signs : test t.window.left * test t.window.right < 0 := by
  obtain ⟨hl,hr⟩ := t.scaled_signs
  rw [t.scaled_eq ⟨le_rfl,t.tests.width.le⟩] at hl
  rw [t.scaled_eq ⟨t.tests.width.le,le_rfl⟩] at hr
  have hf := factor_pos t.short
  have hp := t.tests.tol_pos
  change t.base.dir * (factor t.short*test t.window.left) < _ at hl
  change _ < t.base.dir * (factor t.short*test t.window.right) at hr
  rcases t.base.dir_cases with h|h <;> rw [h] at hl hr
  · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left (by linarith only [hl,hp]) hf.le)
      (pos_of_mul_pos_left (by linarith only [hr,hp]) hf.le)
  · exact mul_neg_of_pos_of_neg (pos_of_mul_pos_left (by linarith only [hl,hp]) hf.le)
      (neg_of_mul_neg_left (by linarith only [hr,hp]) hf.le)

private theorem lower {a v x : ℝ} (ha : 0 < a) (ha' : a ≤ 10^400)
    (hv : t.base.tol < |v|) (he : |a*x-v| ≤ t.base.tol/2) :
    1/10^410 < |x| := by
  have hb := abs_sub_abs_le_abs_sub v (a*x)
  rw [abs_sub_comm,abs_mul,abs_of_pos ha] at hb
  have hc := mul_le_mul_of_nonneg_right ha' (abs_nonneg x)
  linarith only [hv,he,hb,hc,t.tol_lower]

theorem value_bound (hz : z ∈ Icc t.base.left t.base.right) (hs : t.base.tol < |shape t.short z|) :
    1/10^410 < |test (energy t.short z)| := by
  have he := (t.close hz).2.1
  rw [t.scaled_eq hz] at he
  exact t.lower (factor_pos t.short) (by cases t.short <;> norm_num [factor]) hs he

theorem left : 1/10^410 < |test t.window.left| :=
  t.value_bound ⟨le_rfl,t.tests.width.le⟩ t.tests.left_abs

theorem right : 1/10^410 < |test t.window.right| :=
  t.value_bound ⟨t.tests.width.le,le_rfl⟩ t.tests.right_abs

theorem slope (hh : h ∈ t.window.closed) : 1/10^410 < |deriv test h| := by
  obtain ⟨z,hz,rfl⟩ := t.cover hh
  have hs := t.close hz
  have he := hs.2.2
  rw [(scaled_deriv hs.1).deriv] at he
  have hp : 0 < z := t.positive.trans_le hz.1
  have hq : z ≤ 4 := hz.2.trans t.hi.le
  have hg := gain_pos t.short
  have he' : 2*z*gain t.short ≤ 10^400 := calc
    _ ≤ 8*gain t.short := mul_le_mul_of_nonneg_right (by linarith only [hq]) hg.le
    _ ≤ _ := by cases t.short <;> norm_num [gain,factor,speed]
  exact t.lower (by positivity) he' (t.tests.slope_abs hz) he

end Frame
end
end Quartic77.Chord
