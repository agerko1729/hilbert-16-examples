import Quartic75.Low.RCBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The partial polynomial represented by a recurrence state

The differential equation residual is small except for two
coefficients at the highest orders. The state keeps those
coefficients, both endpoint values and a rounded integral.
-/
namespace EllipseRef
open Set MeasureTheory
noncomputable section
set_option autoImplicit false
variable {u v x y t : ℝ} {p : Params} {s : State}

def op (u v x y t f g : ℝ) := (1+u*t+v*t^2)*g-(x+(y-v)*t)*f
def tail (u v x y : ℝ) (s : State) (t : ℝ) :=
  ((x-(s.n:ℝ)*u)*s.cur+(y-(s.n:ℝ)*v)*s.prev)*t^s.n +
  (y-((s.n:ℝ)+1)*v)*s.cur*t^(s.n+1)
def cost (b : ℤ) := 2+2*guard*(b:ℝ)

structure Inv (u v x y : ℝ) (s : State) (f g : ℝ → ℝ) : Prop where
  prev : |s.prev| ≤ s.bound
  cur : |s.cur| ≤ s.bound
  der : ∀ t, HasDerivAt f (g t) t
  lo : f (-1) = s.lo
  hi : f 1 = s.hi
  area : |(∫ t in (-1:ℝ)..1, f t) - 2*s.area| ≤ 2*s.n
  ode : ∀ t, |t| ≤ 1 →
    |op u v x y t (f t) (g t) + tail u v x y s t| ≤ (s.n:ℝ)^2 * cost s.bound

theorem first (p : Params) : Inv u v x y p.first (fun _ => p.init) (fun _ => 0) := by
  refine ⟨by simp [Params.first],by simp [Params.first],fun _ => hasDerivAt_const _ _,rfl,rfl,?_,?_⟩
  · simp only [Params.first,intervalIntegral.integral_const,smul_eq_mul,Nat.cast_zero,mul_zero]
    ring_nf
    simp
  · intro t _
    simp only [Params.first,op,tail,Int.cast_zero,Nat.cast_zero,pow_zero]
    ring_nf
    simp

private theorem sign (n : ℕ) :
    (-1:ℝ)^n = (↑(if n%2=0 then (1:ℤ) else -1):ℝ) := by
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases h : n%2=0
  · simp [h]
  · have he : n%2=1 := by omega
    simp [he]

private theorem integ (n : ℕ) (c : ℤ) :
    |(∫ t in (-1:ℝ)..1, (c:ℝ)*t^n) - 2*(↑(if n%2=0 then c/((n:ℤ)+1) else 0):ℝ)| ≤ 2 := by
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,pow_succ,sign]
  by_cases he : n%2=0
  · simp only [if_pos he,Int.cast_one,one_mul]
    have h := MidChord.Poly.round_one c ((n:ℤ)+1) (by omega)
    rw [Int.cast_add,Int.cast_natCast,Int.cast_one,abs_le] at h
    rw [show (c:ℝ)*((1-(-1))/((n:ℝ)+1)) = 2*((c:ℝ)/((n:ℝ)+1)) by ring,abs_le]
    constructor <;> linarith only [h.1,h.2]
  · simp only [if_neg he,Int.cast_zero,Int.cast_neg,Int.cast_one]
    norm_num

private theorem residual_step (f g : ℝ) :
    op u v x y t (f+(p.coeff s:ℝ)*t^(s.n+1))
      (g+(p.coeff s:ℝ)*((s.n:ℝ)+1)*t^s.n) + tail u v x y (p.step s) t =
      op u v x y t f g + tail u v x y s t +
      (((s.n:ℝ)+1)*(p.coeff s:ℝ) - ((x-(s.n:ℝ)*u)*s.cur+(y-(s.n:ℝ)*v)*s.prev))*t^s.n := by
  unfold op tail
  simp only [Params.step,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem Inv.step {f g : ℝ → ℝ} (h : Inv u v x y s f g) (hp : Fits p u v x y) :
    ∃ F G, Inv u v x y (p.step s) F G := by
  let n := s.n+1
  let c := p.coeff s
  let a : ℝ → ℝ := fun t => (c:ℝ)*t^n
  let b : ℝ → ℝ := fun t => (c:ℝ)*((s.n:ℝ)+1)*t^s.n
  have hmax : s.bound ≤ (p.step s).bound := le_max_left _ _
  have hcur : |(p.step s).cur| ≤ (p.step s).bound := by
    simp only [Params.step,Int.natCast_natAbs]
    exact le_max_right _ _
  refine ⟨fun t => f t+a t,fun t => g t+b t,h.cur.trans hmax,hcur,?_,?_,?_,?_,?_⟩
  · intro t
    have hd := ((hasDerivAt_id' t).pow (s.n+1)).const_mul (c:ℝ)
    apply (h.der t).add (hd.congr_deriv ?_)
    simp only [b,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,mul_assoc]
  · simp only [h.lo,a,Params.step,Int.cast_add,Int.cast_mul,sign]
    change _ + (c:ℝ)*_ = _ + _*(c:ℝ)
    rw [mul_comm]
  · simp only [h.hi,a,one_pow,mul_one,Params.step,Int.cast_add,c]
  · have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (h.der t).continuousAt)
    have ha : Continuous a := by unfold a; fun_prop
    have hb := plus h.area (integ n c)
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]
    simp only [Params.step,Int.cast_add,Nat.cast_add,Nat.cast_one]
    unfold a n c at *
    simp only [Nat.cast_add,Nat.cast_one] at hb
    convert hb using 1
    · congr 1
      ring
    · ring
  · intro t ht
    have h1 : |(s.cur:ℝ)| ≤ s.bound := by exact_mod_cast h.cur
    have h2 : |(s.prev:ℝ)| ≤ s.bound := by exact_mod_cast h.prev
    have h3 : |t^s.n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ht
    have h4 := prod (coeff_error hp s h1 h2) h3
    have he := plus (h.ode t ht) h4
    have hh : 0 ≤ cost s.bound := by
      have h0 := (abs_nonneg _).trans h1
      have := guard_nn
      unfold cost
      positivity
    have hm : cost s.bound ≤ cost (p.step s).bound := by
      unfold cost
      have := guard_nn
      gcongr
    change |op u v x y t (f t+(p.coeff s:ℝ)*t^(s.n+1))
      (g t+(p.coeff s:ℝ)*((s.n:ℝ)+1)*t^s.n) + tail u v x y (p.step s) t| ≤ _
    rw [residual_step]
    refine he.trans ?_
    change (s.n:ℝ)^2 * cost s.bound + ((s.n:ℝ)+1)*cost s.bound*1 ≤
      (↑(s.n+1):ℝ)^2 * cost (p.step s).bound
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ((s.n:ℝ)+1)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.n) hh]

theorem run_inv (hp : Fits p u v x y) (n : ℕ) :
    ∃ f g, Inv u v x y (p.run p.first n) f g := by
  have aux (n : ℕ) (s : State) (hi : ∃ f g, Inv u v x y s f g) :
      ∃ f g, Inv u v x y (p.run s n) f g := by
    induction n generalizing s with
    | zero => exact hi
    | succ n ih =>
      obtain ⟨f,g,h⟩ := hi
      exact ih _ (h.step hp)
  exact aux n p.first ⟨_,_,first p⟩

#print axioms run_inv
end
end EllipseRef
