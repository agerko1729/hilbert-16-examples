import Quartic77.Upper.Full.BoundsRadius
import Quartic77.Full.FOArcSize

/-! Low-order jets with an exact coefficient for the remainder. -/
namespace Whole77.Focus
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192

def tau := scale 680
theorem tp : 0 < tau := scale_pos _
theorem tl : tau ≤ 1 := scale_one _

structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Jet
def eval (x : Jet) := x.a+x.b*tau+x.c*tau^2+x.d*tau^3+x.e*tau^4

def const (u : ℝ) : Jet := ⟨u,0,0,0,0⟩
def lin (u : ℝ) : Jet := ⟨0,u,0,0,0⟩
def cub (u : ℝ) : Jet := ⟨0,0,0,u,0⟩
def neg (x : Jet) : Jet := ⟨-x.a,-x.b,-x.c,-x.d,-x.e⟩
def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩
def sub (x y : Jet) : Jet := add x (neg y)
def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a,
    x.a*y.b+x.b*y.a,
    x.a*y.c+x.b*y.b+x.c*y.a,
    x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a,
    (x.a*y.e)+(x.b*y.d)+(x.b*y.e)*tau^1+(x.c*y.c)+(x.c*y.d)*tau^1+(x.c*y.e)*tau^2+(x.d*y.b)+(x.d*y.c)*tau^1+(x.d*y.d)*tau^2+(x.d*y.e)*tau^3+
    (x.e*y.a)+(x.e*y.b)*tau^1+(x.e*y.c)*tau^2+(x.e*y.d)*tau^3+(x.e*y.e)*tau^4⟩
def sq (x : Jet) := mul x x

theorem ev_const (x : ℝ) : eval (const x) = x := by simp [eval,const]
theorem ev_lin (x : ℝ) : eval (lin x) = x*tau := by simp [eval,lin]
theorem ev_cub (x : ℝ) : eval (cub x) = x*tau^3 := by simp [eval,cub]
theorem ev_neg (x : Jet) : eval (neg x) = -(eval x) := by dsimp only [eval,neg];ring
theorem ev_add (x y : Jet) : eval (add x y) = eval x+eval y := by dsimp only [eval,add];ring
theorem ev_sub (x y : Jet) : eval (sub x y) = eval x-eval y := by rw [sub,ev_add,ev_neg,sub_eq_add_neg]
theorem ev_mul (x y : Jet) : eval (mul x y) = eval x*eval y := by dsimp only [eval,mul];ring
theorem ev_sq (x : Jet) : eval (sq x) = (eval x)^2 := by rw [sq,ev_mul,pow_two]

structure Good (n : ℕ) (x : Jet) : Prop where
  a : |x.a| ≤ G^n
  b : |x.b| ≤ G^n
  c : |x.c| ≤ G^n
  d : |x.d| ≤ G^n
  e : |x.e| ≤ G^n

namespace Good
variable {x y : Jet} {n m : ℕ}
theorem mono (hx : Good n x) (h : n ≤ m) : Good m x :=
  ⟨hx.a.trans (G_mono h),hx.b.trans (G_mono h),hx.c.trans (G_mono h),hx.d.trans (G_mono h),hx.e.trans (G_mono h)⟩
theorem const_good {x : ℝ} (h : |x| ≤ 10^20) : Good 1 (const x) := by
  have hg : |x| ≤ G^1 := by rw [pow_one];exact h.trans G_huge
  have hz : |(0:ℝ)| ≤ G^1 := by rw [abs_zero,pow_one];exact G_pos.le
  exact ⟨hg,hz,hz,hz,hz⟩
theorem lin_good {x : ℝ} (h : |x| ≤ 1) : Good 0 (lin x) := by
  have hg : |x| ≤ G^0 := by rw [pow_zero];exact h
  have hz : |(0:ℝ)| ≤ G^0 := by simp
  exact ⟨hz,hg,hz,hz,hz⟩
theorem cub_good {x : ℝ} (h : |x| ≤ 1) : Good 0 (cub x) := by
  have hg : |x| ≤ G^0 := by rw [pow_zero];exact h
  have hz : |(0:ℝ)| ≤ G^0 := by simp
  exact ⟨hz,hz,hz,hg,hz⟩
theorem neg (hx : Good n x) : Good n (Jet.neg x) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [Jet.neg,abs_neg]
  · exact hx.a
  · exact hx.b
  · exact hx.c
  · exact hx.d
  · exact hx.e
theorem add (hx : Good n x) (hy : Good m y) : Good (max n m+1) (Jet.add x y) := by
  have hg : G^n+G^m ≤ G^(max n m+1) := by
    linarith only [G_mono (le_max_left n m),G_mono (le_max_right n m),
      G_step (show (2:ℝ) ≤ G by linarith only [G_ten]) (max n m)]
  exact ⟨(Full77.ArcSize.plus hx.a hy.a).trans hg,
    (Full77.ArcSize.plus hx.b hy.b).trans hg,
    (Full77.ArcSize.plus hx.c hy.c).trans hg,
    (Full77.ArcSize.plus hx.d hy.d).trans hg,
    (Full77.ArcSize.plus hx.e hy.e).trans hg⟩
theorem sub (hx : Good n x) (hy : Good m y) : Good (max n m+1) (Jet.sub x y) := hx.add hy.neg

private theorem times {a b : ℝ} (ha : |a| ≤ G^n) (hb : |b| ≤ G^m) : |a*b| ≤ G^(n+m) := by
  rw [pow_add];exact Full77.ArcSize.prod ha hb
private theorem timesT (j : ℕ) {a b : ℝ} (ha : |a| ≤ G^n) (hb : |b| ≤ G^m) : |a*b*tau^j| ≤ G^(n+m) := by
  rw [abs_mul,abs_of_pos (pow_pos tp j)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ tp.le tl)).trans (times ha hb)
theorem mul (hx : Good n x) (hy : Good m y) : Good (n+m+1) (Jet.mul x y) := by
  have hd := G_step (show (15:ℝ) ≤ G by linarith only [G_huge]) (n+m)
  have hp := pow_pos G_pos (n+m)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (times hx.a hy.a).trans (by linarith only [hd,hp])
  · exact (Full77.ArcSize.plus (times hx.a hy.b)
      (times hx.b hy.a)).trans (by linarith only [hd,hp])
  · exact (Full77.ArcSize.plus (Full77.ArcSize.plus (times hx.a hy.c)
      (times hx.b hy.b))
      (times hx.c hy.a)).trans (by linarith only [hd,hp])
  · exact (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (times hx.a hy.d)
      (times hx.b hy.c))
      (times hx.c hy.b))
      (times hx.d hy.a)).trans (by linarith only [hd,hp])
  · exact (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (Full77.ArcSize.plus (times hx.a hy.e)
      (times hx.b hy.d))
      (timesT 1 hx.b hy.e))
      (times hx.c hy.c))
      (timesT 1 hx.c hy.d))
      (timesT 2 hx.c hy.e))
      (times hx.d hy.b))
      (timesT 1 hx.d hy.c))
      (timesT 2 hx.d hy.d))
      (timesT 3 hx.d hy.e))
      (times hx.e hy.a))
      (timesT 1 hx.e hy.b))
      (timesT 2 hx.e hy.c))
      (timesT 3 hx.e hy.d))
      (timesT 4 hx.e hy.e)).trans (by linarith only [hd,hp])
theorem sq (hx : Good n x) : Good (n+n+1) (Jet.sq x) := hx.mul hx
end Good
end Jet
end
end Whole77.Focus
