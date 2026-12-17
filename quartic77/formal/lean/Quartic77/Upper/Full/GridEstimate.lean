import Quartic77.Upper.Full.Observation

/-! From integer residual checks to pointwise inequalities. -/
namespace Whole77.Broad
open Bivariate
set_option autoImplicit false

structure Run where
  layout : Layout
  level : ℕ
  precision : ℕ
  den : ℤ

def Run.checked (u : Run) (s : Slab) (p : Panel) (o : Op) : Prop :=
  u.layout.bits ≤ 2240 ∧ 0 < u.den ∧ (tests u.layout u.level s p o).check u.precision u.den
  deriving Decidable
def Run.checkedAll (u : Run) (s : Slab) (p : Panel) : Prop :=
  u.checked s p .turn ∧ u.checked s p .guide ∧ u.checked s p .score
  deriving Decidable

theorem Run.get {u : Run} {s : Slab} {p : Panel} (h : u.checkedAll s p) (o : Op) : u.checked s p o := by
  cases o
  · exact h.1
  · exact h.2.1
  · exact h.2.2

noncomputable section
def result (s : Slab) (p : Panel) (o : Op) (t z : ℂ) := ((lift t z).point s p).act o
def answer (s : Slab) (p : Panel) (o : Op) (t z : ℝ) := ((real t z).point s p).act o

def same (x : ℝ) (y : ℂ) := y=(x:ℂ)
theorem same_algebra : Algebra same where
  zero := by norm_num [same]
  one := by norm_num [same]
  two := by norm_num [same]
  five := by norm_num [same]
  add := by intro x y w z he hn;unfold same at *;rw [he,hn,Complex.ofReal_add]
  sub := by intro x y w z he hn;unfold same at *;rw [he,hn,Complex.ofReal_sub]
  mul := by intro x y w z he hn;unfold same at *;rw [he,hn,Complex.ofReal_mul]

theorem real_link (t z : ℝ) : Observation.Link same (real t z) (lift t z) := by
  have he : Keys same (coeff 0) cast := by
    constructor <;> first | rfl | norm_num [same,coeff,cast]
  exact ⟨he,rfl,rfl,fun _ => rfl,fun _ => series_cast _ _ _⟩
theorem result_cast (s : Slab) (p : Panel) (o : Op) (t z : ℝ) :
    result s p o t z = (answer s p o t z:ℂ) :=
  Observation.transfer (real_link t z) same_algebra s p o

def traceKeys : Coeff (ℂ→ℂ) where
  m := fun _ => cast.m
  nu := fun _ => cast.nu
  p := fun _ => cast.p
  q := fun _ => cast.q
  c := fun _ => cast.c
  e := fun _ => cast.e
  d := fun _ => cast.d
  U0 := fun _ => cast.U0
  W0 := fun _ => cast.W0
  gamma := fun _ => cast.gamma
  g := fun _ => cast.g
  a0 := fun _ => cast.a0
  a1 := fun _ => cast.a1
  a2 := fun _ => cast.a2
  a3 := fun _ => cast.a3
  a4 := fun _ => cast.a4
  a5 := fun _ => cast.a5
  t0 := fun _ => cast.t0
  t1 := fun _ => cast.t1
  t3 := fun _ => cast.t3
  t5 := fun _ => cast.t5
  uU := fun _ => cast.uU
  uW := fun _ => cast.uW
  r0 := fun _ => cast.r0
  r1 := fun _ => cast.r1
  r2 := fun _ => cast.r2
  s0 := fun _ => cast.s0
  s1 := fun _ => cast.s1
  s2 := fun _ => cast.s2
  scale := fun _ => 1
def hol (t : ℂ) : Observation (ℂ→ℂ) :=
  ⟨traceKeys,fun _ => t,id,fun q _ => (q:ℝ),fun p => series p t⟩
def equiv (z : ℂ) (f : ℂ→ℂ) (x : ℂ) := Differentiable ℂ f ∧ f z=x

theorem equiv_const (z x : ℂ) : equiv z (fun _ => x) x := ⟨differentiable_const _,rfl⟩
theorem equiv_algebra (z : ℂ) : Algebra (equiv z) where
  zero := equiv_const _ _
  one := equiv_const _ _
  two := equiv_const _ _
  five := equiv_const _ _
  add := fun h g => ⟨h.1.add g.1,congrArg₂ (·+·) h.2 g.2⟩
  sub := fun h g => ⟨h.1.sub g.1,congrArg₂ (·-·) h.2 g.2⟩
  mul := fun h g => ⟨h.1.mul g.1,congrArg₂ (·*·) h.2 g.2⟩
theorem complex_link (t z : ℂ) : Observation.Link (equiv z) (hol t) (lift t z) := by
  have he : Keys (equiv z) traceKeys cast := by constructor <;> exact equiv_const _ _
  exact ⟨he,equiv_const _ _,⟨differentiable_id,rfl⟩,fun _ => equiv_const _ _,fun p => ⟨series_holo p t,rfl⟩⟩

theorem result_holo (s : Slab) (p : Panel) (o : Op) (t : ℂ) : Differentiable ℂ (result s p o t) := by
  have h (z : ℂ) := Observation.transfer (complex_link t z) (equiv_algebra z) s p o
  have he : ((hol t).point s p).act o=result s p o t := funext fun z => (h z).2
  rw [←he];exact (h 0).1

def Run.radius (u : Run) : ℝ := 1/Full77.Pack.unit u.level
theorem Run.bound {u : Run} {s : Slab} {p : Panel} {o : Op} (h : u.checked s p o)
    {t : ℂ} (ht : ‖t‖≤1) : disk (result s p o t) u.radius (1/u.den) := by
  intro z hz
  have hi := Full77.Pack.unit_pos u.level
  have hg : (0:ℝ) < Full77.Pack.unit u.level := Int.cast_pos.mpr hi
  let q := z*(Full77.Pack.unit u.level:ℂ)
  have hq : ‖q‖≤1 := by
    rw [show q=z*(Full77.Pack.unit u.level:ℂ) from rfl,norm_mul,At.norm_int,abs_of_pos hi]
    exact (le_div_iff₀ hg).mp hz
  have he : scaled u.level q=z := mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hi.ne')
  let a : At u.layout := ⟨q,t,hq,ht⟩
  have hv := (evaluated a u.level h.1 s p o).check h.2.2 h.2.1
  change ‖result s p o t (scaled u.level q)‖ ≤ _ at hv
  rw [he] at hv;exact hv

def elevation (s : Slab) (x : ℝ) := (s.center:ℝ)+(s.slope:ℝ)*x

theorem Run.direct {u : Run} {s : Slab} {p : Panel} (h : u.checkedAll s p)
    {x t : ℝ} (hx : |x| ≤ u.radius) (ht : |t| ≤ 1)
    (hr : 1/(u.den:ℝ) ≤ elevation s x^12/10^50) (o : Op) :
    |answer s p o t x| ≤ elevation s x^12/10^50 := by
  have hv : ‖(t:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he : ‖(x:ℂ)‖ ≤ u.radius := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hh := (Run.bound (Run.get h o) hv _ he).trans hr
  rwa [result_cast,Complex.norm_real,Real.norm_eq_abs] at hh

theorem Run.relative {u v : Run} {s : Slab} {p : Panel} (h : u.checkedAll s p) (g : v.checkedAll s p)
    (h0 : s.center=0) (hu : u.radius=1)
    (hh : 1/(u.den:ℝ) ≤ (s.slope:ℝ)^12/10^50) (hg : 1/(v.den:ℝ) ≤ (s.slope:ℝ)^12/10^50*v.radius^12)
    {x t : ℝ} (hx : v.radius ≤ x) (hx' : x ≤ 1) (ht : |t| ≤ 1) (o : Op) :
    |answer s p o t x| ≤ elevation s x^12/10^50 := by
  have hv : ‖(t:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hpos : 0 < v.radius := one_div_pos.mpr (Int.cast_pos.mpr (Full77.Pack.unit_pos _))
  have hw : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos.trans_le hx)]
  have hi : disk (result s p o t) v.radius ((s.slope:ℝ)^12/10^50*v.radius^12) :=
    fun z hz => (Run.bound (Run.get g o) hv z hz).trans hg
  have ho : disk (result s p o t) 1 ((s.slope:ℝ)^12/10^50) := by
    rw [←hu]
    exact fun z hz => (Run.bound (Run.get h o) hv z hz).trans hh
  have he := annulus (result_holo s p o t) hpos hi ho (z:=(x:ℂ)) (by rwa [hw]) (by rwa [hw])
  rw [hw,result_cast,Complex.norm_real,Real.norm_eq_abs] at he
  rw [elevation,h0,Rat.cast_zero,zero_add,mul_pow]
  exact he.trans_eq (by ring)

end
end Whole77.Broad
