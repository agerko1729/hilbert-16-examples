import Quartic77.Model.Bi
import Mathlib.Tactic.FieldSimp

/-! # Enclosures in units of 10⁻³⁸⁰ on the unit bidisc -/

namespace Quartic77.Chord

set_option exponentiation.threshold 512

def M : ℤ := 10^380
theorem Mpos : 0 < M := by unfold M; positivity
theorem Mreal : (0:ℝ) < M := by exact_mod_cast Mpos
theorem Mval : (M:ℝ) = 10^380 := by rw [M,Int.cast_pow,Int.cast_ofNat]

structure Box where
  data : Bi
  err : ℤ

namespace Box

def Within (b : Box) (x y v : ℝ) : Prop :=
  |b.data.eval x y - (M:ℝ)*v| ≤ b.err

variable {a b : Box} {x y u v : ℝ}

def lim (a : Box) : ℤ := (Bi.weight 1 a.data + a.err)/M+1

theorem sizes (h : a.Within x y u) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |u| ≤ a.lim ∧ |a.data.eval x y/(M:ℝ)| ≤ a.lim := by
  have hq := Bi.weight_bound a.data 1 (by norm_num) (by simpa using hx) (by simpa using hy)
  have hp := (Row.ediv_bounds (Bi.weight 1 a.data + a.err) M Mpos).2
  rw [div_le_iff₀ Mreal,Int.cast_add] at hp
  have he : 0 ≤ (a.err:ℝ) := (abs_nonneg _).trans h
  have hu := abs_sub_abs_le_abs_sub ((M:ℝ)*u) (a.data.eval x y)
  rw [abs_sub_comm, abs_mul, abs_of_pos Mreal] at hu
  unfold Within at h
  unfold lim
  rw [Int.cast_add,Int.cast_one]
  constructor
  · apply (mul_le_mul_iff_of_pos_right Mreal).mp
    linarith only [hq,hp,hu,h]
  · rw [abs_div,abs_of_pos Mreal,div_le_iff₀ Mreal]
    linarith only [hq,hp,he]

def ofData (b : Bi) : Box := ⟨b,0⟩

theorem ofData_ok (b : Bi) (x y : ℝ) :
    (ofData b).Within x y (b.eval x y / (M:ℝ)) := by
  simp only [ofData,Within,mul_div_cancel₀ _ Mreal.ne',sub_self,abs_zero,Int.cast_zero,le_refl]

def const (v : ℤ) : Box := ⟨[[v]],2⟩
theorem const_ok {v : ℤ} {u x y : ℝ} (h : |(v:ℝ) - (M:ℝ)*u| ≤ 2) :
    (const v).Within x y u := by
  simpa only [Within,const,Bi.eval,Tangency.IntPoly.eval,mul_zero,add_zero,Int.cast_ofNat] using h

def int (v : ℤ) : Box := ⟨[[M*v]],0⟩
theorem int_ok (v : ℤ) (x y : ℝ) : (int v).Within x y (v:ℝ) := by
  simp [Within,int,Bi.eval,Tangency.IntPoly.eval]

def plus (a b : Box) : Box := ⟨Bi.add a.data b.data, a.err+b.err⟩
def times (v : ℤ) (b : Box) : Box := ⟨Bi.scale v b.data, |v| * b.err⟩
def minus (a b : Box) : Box := plus a (times (-1) b)
def prod (a b : Box) : Box :=
  let p := Bi.mul a.data b.data
  ⟨Bi.divide M p, Bi.count p+a.lim*b.err + b.lim*a.err⟩

theorem Within.plus (h : a.Within x y u) (k : b.Within x y v) :
    (a.plus b).Within x y (u+v) := by
  simp only [Box.plus,Within,Bi.add_eval,Int.cast_add]
  rw [show a.data.eval x y + b.data.eval x y - (M:ℝ)*(u+v) =
      (a.data.eval x y-(M:ℝ)*u)+(b.data.eval x y-(M:ℝ)*v) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Within.times (h : b.Within x y v) (a : ℤ) :
    (times a b).Within x y ((a:ℝ)*v) := by
  simp only [Box.times,Within,Bi.scale_eval,Int.cast_mul,Int.cast_abs]
  rw [mul_left_comm (M:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Within.minus (h : a.Within x y u) (k : b.Within x y v) :
    (a.minus b).Within x y (u-v) := by
  simpa only [Box.minus,sub_eq_add_neg,Int.cast_neg,Int.cast_one,neg_one_mul] using h.plus (k.times (-1))

theorem Within.prod (h : a.Within x y u) (k : b.Within x y v)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (a.prod b).Within x y (u*v) := by
  let c := Bi.eval (Bi.divide M (Bi.mul a.data b.data)) x y
  let A := a.data.eval x y
  let B := b.data.eval x y
  have hr := Bi.divide_bound M Mpos (Bi.mul a.data b.data) hx hy
  rw [Bi.mul_eval] at hr
  change |c - A*B/(M:ℝ)| ≤ _ at hr
  have hu := (sizes h hx hy).1
  have hv := (sizes k hx hy).2
  change |B/(M:ℝ)| ≤ (b.lim:ℝ) at hv
  change |A-(M:ℝ)*u| ≤ (a.err:ℝ) at h
  change |B-(M:ℝ)*v| ≤ (b.err:ℝ) at k
  change |c-(M:ℝ)*(u*v)| ≤ (↑(Bi.count (Bi.mul a.data b.data)+a.lim*b.err+b.lim*a.err):ℝ)
  rw [show c-(M:ℝ)*(u*v) =
      c-A*B/(M:ℝ) + u*(B-(M:ℝ)*v) + (B/(M:ℝ))*(A-(M:ℝ)*u) by field_simp [Mreal.ne']; ring,
      Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_mul]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add hr ?_)) ?_
  · rw [abs_mul]
    exact mul_le_mul hu k (abs_nonneg _) ((abs_nonneg _).trans hu)
  · rw [abs_mul]
    exact mul_le_mul hv h (abs_nonneg _) ((abs_nonneg _).trans hv)

/-- Bounds can be re-evaluated on smaller parabolic neighborhoods. -/
theorem Within.weighted (h : b.Within x y v) (d : ℤ) (hd : 0 < d)
    (hx : |x| ≤ 1/(d:ℝ)) (hy : |y| ≤ 1/((d*d:ℤ):ℝ)) :
    (M:ℝ)*|v| ≤ (↑(Bi.weight d b.data+b.err):ℝ) := by
  have hp := Bi.weight_bound b.data d hd hx hy
  have he := abs_sub_abs_le_abs_sub ((M:ℝ)*v) (b.data.eval x y)
  rw [abs_sub_comm,abs_mul,abs_of_pos Mreal] at he
  rw [Int.cast_add]
  unfold Within at h
  linarith only [hp,he,h]

end Box
end Quartic77.Chord
