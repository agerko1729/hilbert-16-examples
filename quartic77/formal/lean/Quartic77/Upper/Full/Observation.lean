import Quartic77.Upper.Full.GridAlgebra
import Quartic77.Upper.Full.GridData
import Quartic77.Upper.Full.Annulus

/-! Interpreting a panel over a strip of heights. -/
namespace Whole77.Broad
open Bivariate
open Full77.Level (Rows)
open MidChord.Poly (P)
set_option autoImplicit false

structure Slab where
  center : ℚ
  slope : ℚ
  b : P
  ρ : P
  β : P
  V : P

structure Panel where
  lo : ℚ
  hi : ℚ
  v : Rows
  a : Rows
  z : Rows

def column (p : P) : Rows := p.map (fun a => [a])
def Panel.center (p : Panel) := (p.lo+p.hi)/2
def Panel.scale (p : Panel) := (p.hi-p.lo)/2

structure Observation (α : Type) where
  keys : Coeff α
  arc : α
  ht : α
  q : ℚ → α
  see : Rows → α

namespace Observation
variable {α β : Type}
variable [Add α] [Sub α] [Mul α] [OfNat α 1]
def point (o : Observation α) (s : Slab) (p : Panel) : Point α :=
  let elev := o.q s.center + o.q s.slope * o.ht
  let di := o.q (1/p.scale)
  { keys := {o.keys with scale:=1-elev}
    t := o.q p.center + o.q p.scale*o.arc
    elev := elev
    v := o.see p.v
    vd := di*o.see (Full77.Level.dx p.v)
    A := o.see p.a
    Ad := di*o.see (Full77.Level.dx p.a)
    Hd := di*o.see (Full77.Level.dx p.z)
    b := o.see (column s.b)
    V := o.see (column s.V)
    beta := o.see (column s.β)
    ro := o.see (column s.ρ) }

structure Link (rel : α→β→Prop) (i : Observation α) (j : Observation β) : Prop where
  keys : Keys rel i.keys j.keys
  arc : rel i.arc j.arc
  ht : rel i.ht j.ht
  q : ∀ z, rel (i.q z) (j.q z)
  see : ∀ z, rel (i.see z) (j.see z)

variable [OfNat α 0] [OfNat α 2] [OfNat α 5] [Add β] [Sub β] [Mul β]
  [OfNat β 0] [OfNat β 1] [OfNat β 2] [OfNat β 5]

theorem transfer {rel : α→β→Prop} {i : Observation α} {j : Observation β}
    (h : Link rel i j) (S : Algebra rel) (s : Slab) (p : Panel) (f : Op) :
    rel ((i.point s p).act f) ((j.point s p).act f) := by
  have he := S.add (h.q s.center) (S.mul (h.q s.slope) h.ht)
  have hk : Keys rel (i.point s p).keys (j.point s p).keys :=
    { m:=h.keys.m, nu:=h.keys.nu, p:=h.keys.p, q:=h.keys.q, c:=h.keys.c, e:=h.keys.e, d:=h.keys.d, U0:=h.keys.U0, W0:=h.keys.W0, gamma:=h.keys.gamma, g:=h.keys.g, a0:=h.keys.a0, a1:=h.keys.a1, a2:=h.keys.a2, a3:=h.keys.a3, a4:=h.keys.a4, a5:=h.keys.a5, t0:=h.keys.t0, t1:=h.keys.t1, t3:=h.keys.t3, t5:=h.keys.t5, uU:=h.keys.uU, uW:=h.keys.uW, r0:=h.keys.r0, r1:=h.keys.r1, r2:=h.keys.r2, s0:=h.keys.s0, s1:=h.keys.s1, s2:=h.keys.s2
      scale := S.sub S.one he }
  apply Bridge.result _ S f
  refine ⟨hk,S.add (h.q _) (S.mul (h.q _) h.arc),he,h.see _,S.mul (h.q _) (h.see _),
    h.see _,S.mul (h.q _) (h.see _),h.see _,h.see _,h.see _,h.see _,S.mul (h.q _) (h.see _)⟩
end Observation

def field (l : Layout) : Coeff (Grid l) where
  m := Grid.lookup l Full77.Packed.FieldCode.m
  nu := Grid.lookup l Full77.Packed.FieldCode.nu
  p := Grid.lookup l Full77.Packed.FieldCode.p
  q := Grid.lookup l Full77.Packed.FieldCode.q
  c := Grid.lookup l Full77.Packed.FieldCode.c
  e := Grid.lookup l Full77.Packed.FieldCode.e
  d := Grid.lookup l Full77.Packed.FieldCode.d
  U0 := Grid.lookup l Full77.Packed.FieldCode.U0
  W0 := Grid.lookup l Full77.Packed.FieldCode.W0
  gamma := Grid.lookup l Full77.Packed.FieldCode.gamma
  g := Grid.lookup l Full77.Packed.FieldCode.g
  a0 := Grid.lookup l Full77.Packed.FieldCode.a0
  a1 := Grid.lookup l Full77.Packed.FieldCode.a1
  a2 := Grid.lookup l Full77.Packed.FieldCode.a2
  a3 := Grid.lookup l Full77.Packed.FieldCode.a3
  a4 := Grid.lookup l Full77.Packed.FieldCode.a4
  a5 := Grid.lookup l Full77.Packed.FieldCode.a5
  t0 := Grid.lookup l Full77.Packed.FieldCode.t0
  t1 := Grid.lookup l Full77.Packed.FieldCode.t1
  t3 := Grid.lookup l Full77.Packed.FieldCode.t3
  t5 := Grid.lookup l Full77.Packed.FieldCode.t5
  uU := Grid.lookup l Full77.Packed.FieldCode.uU
  uW := Grid.lookup l Full77.Packed.FieldCode.uW
  r0 := Grid.lookup l Full77.Packed.FieldCode.r0
  r1 := Grid.lookup l Full77.Packed.FieldCode.r1
  r2 := Grid.lookup l Full77.Packed.FieldCode.r2
  s0 := Grid.lookup l Full77.Packed.FieldCode.s0
  s1 := Grid.lookup l Full77.Packed.FieldCode.s1
  s2 := Grid.lookup l Full77.Packed.FieldCode.s2
  scale := 1

def see (l : Layout) (j : ℕ) : Observation (Grid l) :=
  ⟨field l, wave l [0,l.S] 0, readOne l j 1 [Full77.Level.S], Grid.rat l,fun p => read l j p 0⟩

def tests (l : Layout) (j : ℕ) (s : Slab) (p : Panel) (o : Op) :=
  ((see l j).point s p).act o

noncomputable section
def real (t x : ℝ) : Observation ℝ := ⟨coeff 0,t,x,fun q => q,fun p => Full77.Level.val p t x⟩
def cast : Coeff ℂ where
  m := (coeff 0).m
  nu := (coeff 0).nu
  p := (coeff 0).p
  q := (coeff 0).q
  c := (coeff 0).c
  e := (coeff 0).e
  d := (coeff 0).d
  U0 := (coeff 0).U0
  W0 := (coeff 0).W0
  gamma := (coeff 0).gamma
  g := (coeff 0).g
  a0 := (coeff 0).a0
  a1 := (coeff 0).a1
  a2 := (coeff 0).a2
  a3 := (coeff 0).a3
  a4 := (coeff 0).a4
  a5 := (coeff 0).a5
  t0 := (coeff 0).t0
  t1 := (coeff 0).t1
  t3 := (coeff 0).t3
  t5 := (coeff 0).t5
  uU := (coeff 0).uU
  uW := (coeff 0).uW
  r0 := (coeff 0).r0
  r1 := (coeff 0).r1
  r2 := (coeff 0).r2
  s0 := (coeff 0).s0
  s1 := (coeff 0).s1
  s2 := (coeff 0).s2
  scale := 1
def lift (t x : ℂ) : Observation ℂ := ⟨cast,t,x,fun q => (q:ℝ),fun p => series p t x⟩

theorem observed {l : Layout} (t : At l) (j : ℕ) (h : l.bits ≤ 2240) :
    Observation.Link (Grid.Fits t) (see l j) (lift t.v (scaled j t.u)) := by
  have hm := Full77.Packed.field_fits 0
  have hz : Grid.Fits t (1:Grid l) 1 := by
    change Grid.Fits t (Grid.lit l (l.S*(1:ℕ)) 0) 1
    simpa only [Nat.cast_one] using Grid.Fits.num (t:=t) 1
  have hk : Keys (Grid.Fits t) (field l) cast :=
    { m := Grid.Fits.lookup h hm.m
      nu := Grid.Fits.lookup h hm.nu
      p := Grid.Fits.lookup h hm.p
      q := Grid.Fits.lookup h hm.q
      c := Grid.Fits.lookup h hm.c
      e := Grid.Fits.lookup h hm.e
      d := Grid.Fits.lookup h hm.d
      U0 := Grid.Fits.lookup h hm.U0
      W0 := Grid.Fits.lookup h hm.W0
      gamma := Grid.Fits.lookup h hm.gamma
      g := Grid.Fits.lookup h hm.g
      a0 := Grid.Fits.lookup h hm.a0
      a1 := Grid.Fits.lookup h hm.a1
      a2 := Grid.Fits.lookup h hm.a2
      a3 := Grid.Fits.lookup h hm.a3
      a4 := Grid.Fits.lookup h hm.a4
      a5 := Grid.Fits.lookup h hm.a5
      t0 := Grid.Fits.lookup h hm.t0
      t1 := Grid.Fits.lookup h hm.t1
      t3 := Grid.Fits.lookup h hm.t3
      t5 := Grid.Fits.lookup h hm.t5
      uU := Grid.Fits.lookup h hm.uU
      uW := Grid.Fits.lookup h hm.uW
      r0 := Grid.Fits.lookup h hm.r0
      r1 := Grid.Fits.lookup h hm.r1
      r2 := Grid.Fits.lookup h hm.r2
      s0 := Grid.Fits.lookup h hm.s0
      s1 := Grid.Fits.lookup h hm.s1
      s2 := Grid.Fits.lookup h hm.s2
      scale := hz }
  refine ⟨hk,?_,?_,fun q => Grid.Fits.rat q,read_input t j h⟩
  · have ha := wave_fits t [0,l.S] 0
    have hs : (l.S:ℂ)≠0 := Int.cast_ne_zero.mpr l.sp.ne'
    change Grid.Fits t _ t.v
    simpa only [Bivariate.row,pow_zero,one_mul,Int.cast_zero,zero_add,add_zero,mul_zero,mul_div_cancel_right₀ _ hs] using ha
  · have ha := one_fits t j h [Full77.Level.S] 1
    have hs : (Full77.Level.S:ℂ)≠0 := Int.cast_ne_zero.mpr (Full77.Pack.unit_pos _).ne'
    change Grid.Fits t _ (scaled j t.u)
    simpa only [Bivariate.row,pow_one,mul_zero,add_zero,div_self hs,mul_one] using ha

theorem arena {l : Layout} (t : At l) : Algebra (Grid.Fits t) where
  zero := by
    change Grid.Fits t (Grid.lit l (l.S*(0:ℕ)) 0) 0
    simpa only [Nat.cast_zero] using Grid.Fits.num (t:=t) 0
  one := by
    change Grid.Fits t (Grid.lit l (l.S*(1:ℕ)) 0) 1
    simpa only [Nat.cast_one] using Grid.Fits.num (t:=t) 1
  two := by
    change Grid.Fits t (Grid.lit l (l.S*(2:ℕ)) 0) 2
    simpa only [Nat.cast_ofNat] using Grid.Fits.num (t:=t) 2
  five := by
    change Grid.Fits t (Grid.lit l (l.S*(5:ℕ)) 0) 5
    simpa only [Nat.cast_ofNat] using Grid.Fits.num (t:=t) 5
  add := Grid.Fits.add
  sub := Grid.Fits.sub
  mul := Grid.Fits.mul

theorem evaluated {l : Layout} (t : At l) (j : ℕ) (h : l.bits ≤ 2240)
    (s : Slab) (p : Panel) (o : Op) :
    Grid.Fits t (tests l j s p o) (((lift t.v (scaled j t.u)).point s p).act o) :=
  Observation.transfer (observed t j h) (arena t) s p o

end
end Whole77.Broad
