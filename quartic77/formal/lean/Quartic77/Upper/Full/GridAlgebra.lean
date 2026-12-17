import Quartic77.Upper.Full.BroadFormula

/-! The same finite list of polynomial operations is interpreted over
the reals, the complex numbers and the packed coefficient format. -/
namespace Whole77.Broad
set_option autoImplicit false

inductive Op where
  | turn | guide | score

structure Point (α : Type) where
  keys : Coeff α
  t : α
  elev : α
  v : α
  vd : α
  A : α
  Ad : α
  b : α
  V : α
  ro : α
  beta : α
  Hd : α

variable {α β : Type} [Add α] [Sub α] [Mul α] [OfNat α 0] [OfNat α 1] [OfNat α 2] [OfNat α 5]
  [Add β] [Sub β] [Mul β] [OfNat β 0] [OfNat β 1] [OfNat β 2] [OfNat β 5]

def Point.act (p : Point α) : Op → α
  | .turn => p.keys.turn p.t 1 p.v p.vd
  | .guide => p.keys.gauge p.t 1 p.v p.Ad
  | .score => p.keys.score p.t 1 p.v p.vd p.A p.Ad p.b p.elev p.V p.ro p.beta p.Hd

structure Algebra (rel : α→β→Prop) : Prop where
  zero : rel 0 0
  one : rel 1 1
  two : rel 2 2
  five : rel 5 5
  add : ∀ {x y z w}, rel x y → rel z w → rel (x+z) (y+w)
  sub : ∀ {x y z w}, rel x y → rel z w → rel (x-z) (y-w)
  mul : ∀ {x y z w}, rel x y → rel z w → rel (x*z) (y*w)

structure Keys (rel : α→β→Prop) (a : Coeff α) (b : Coeff β) : Prop where
  m : rel a.m b.m
  nu : rel a.nu b.nu
  scale : rel a.scale b.scale
  p : rel a.p b.p
  q : rel a.q b.q
  c : rel a.c b.c
  e : rel a.e b.e
  d : rel a.d b.d
  U0 : rel a.U0 b.U0
  W0 : rel a.W0 b.W0
  gamma : rel a.gamma b.gamma
  g : rel a.g b.g
  a0 : rel a.a0 b.a0
  a1 : rel a.a1 b.a1
  a2 : rel a.a2 b.a2
  a3 : rel a.a3 b.a3
  a4 : rel a.a4 b.a4
  a5 : rel a.a5 b.a5
  t0 : rel a.t0 b.t0
  t1 : rel a.t1 b.t1
  t3 : rel a.t3 b.t3
  t5 : rel a.t5 b.t5
  uU : rel a.uU b.uU
  uW : rel a.uW b.uW
  r0 : rel a.r0 b.r0
  r1 : rel a.r1 b.r1
  r2 : rel a.r2 b.r2
  s0 : rel a.s0 b.s0
  s1 : rel a.s1 b.s1
  s2 : rel a.s2 b.s2
structure Bridge (rel : α→β→Prop) (x : Point α) (y : Point β) : Prop where
  keys : Keys rel x.keys y.keys
  t : rel x.t y.t
  elev : rel x.elev y.elev
  v : rel x.v y.v
  vd : rel x.vd y.vd
  A : rel x.A y.A
  Ad : rel x.Ad y.Ad
  b : rel x.b y.b
  V : rel x.V y.V
  ro : rel x.ro y.ro
  beta : rel x.beta y.beta
  Hd : rel x.Hd y.Hd

theorem Bridge.result {rel : α→β→Prop} {x : Point α} {y : Point β}
    (h : Bridge rel x y) (S : Algebra rel) (o : Op) : rel (x.act o) (y.act o) := by
  have pB1 := (S.sub (S.mul h.keys.U0 (S.sub S.one (S.mul h.t h.t))) (S.mul (S.mul S.two h.keys.W0) h.t))
  have pB2 := (S.add (S.mul h.keys.W0 (S.sub S.one (S.mul h.t h.t))) (S.mul (S.mul S.two h.keys.U0) h.t))
  have pB1d := (S.mul (S.add (S.mul h.keys.U0 h.t) h.keys.W0) (S.sub S.zero (S.mul S.two S.one)))
  have pB2d := (S.mul (S.sub h.keys.U0 (S.mul h.keys.W0 h.t)) (S.mul S.two S.one))
  have pJ := (S.add (S.mul pB1 pB1) (S.mul pB2 pB2))
  have pL := (S.add (S.mul h.keys.p (S.mul pB1 pB1)) (S.mul h.keys.q (S.mul pB2 pB2)))
  have pQ := (S.sub S.one (S.mul (S.mul h.keys.scale (S.mul h.v h.v)) pJ))
  have pK := (S.sub S.one (S.mul (S.mul h.keys.scale (S.mul h.v h.v)) pL))
  have pleft := (S.add (S.mul (S.sub h.t h.beta) (S.sub h.t h.beta)) (S.mul h.elev (S.mul h.ro h.ro)))
  have pright := (S.add (S.mul (S.add S.one (S.mul h.beta h.t)) (S.add S.one (S.mul h.beta h.t))) (S.mul (S.mul h.elev (S.mul h.ro h.ro)) (S.mul h.t h.t)))
  have pden := (S.add (S.mul (S.mul h.keys.m pJ) pK) (S.mul pL pQ))
  have pU := (S.mul h.v pB1)
  have pW := (S.mul h.v pB2)
  have pX := (S.add (S.mul h.keys.c pU) (S.mul h.keys.e pW))
  have pY := (S.sub (S.mul h.keys.c pW) (S.mul h.keys.e pU))
  have pJd := (S.mul S.two (S.add (S.mul pB1 pB1d) (S.mul pB2 pB2d)))
  have pLd := (S.mul S.two (S.add (S.mul (S.mul h.keys.p pB1) pB1d) (S.mul (S.mul h.keys.q pB2) pB2d)))
  have pshift := (S.add (S.mul h.keys.uU pU) (S.mul h.keys.uW pW))
  have pos := (S.mul (S.mul h.keys.scale pQ) (S.sub (S.mul h.keys.a2 pW) (S.mul h.keys.a5 pU)))
  have pou := (S.sub (S.mul pos pU) (S.add (S.add h.keys.a3 (S.mul h.keys.a4 pQ)) (S.mul h.keys.a5 (S.mul pQ pQ))))
  have pow := (S.add (S.mul pos pW) (S.add (S.add h.keys.a0 (S.mul h.keys.a1 pQ)) (S.mul h.keys.a2 (S.mul pQ pQ))))
  have pcurl := (S.sub (S.sub (S.mul (S.mul (S.mul S.two pU) (S.add pK (S.mul h.keys.p pQ))) pow) (S.mul (S.mul (S.mul S.two pW) (S.add pK (S.mul h.keys.q pQ))) pou)) (S.mul (S.mul pQ pK) (S.add (S.mul pU (S.add (S.mul S.two h.keys.a1) (S.mul (S.mul S.five h.keys.a2) pQ))) (S.mul pW (S.add (S.mul S.two h.keys.a4) (S.mul (S.mul S.five h.keys.a5) pQ))))))
  have pD := (S.sub (S.mul h.keys.d h.keys.d) (S.mul h.keys.scale (S.mul pY pY)))
  have ptodd := (S.mul pX (S.add h.keys.t1 (S.mul (S.mul h.keys.scale (S.mul pX pX)) (S.add h.keys.t3 (S.mul (S.mul h.keys.t5 h.keys.scale) (S.mul pX pX))))))
  have pturn := (S.add (S.mul (S.mul S.two pden) h.vd) (S.mul h.v (S.add (S.mul (S.mul h.keys.m pJd) pK) (S.mul pLd pQ))))
  have pgauge := (S.sub (S.mul (S.mul (S.mul (S.mul S.two pQ) pK) pden) h.Ad) (S.mul (S.mul h.keys.m (S.sub (S.mul pB1 pB2d) (S.mul pB2 pB1d))) pcurl))
  have pUd := (S.add (S.mul h.vd pB1) (S.mul h.v pB1d))
  have pWd := (S.add (S.mul h.vd pB2) (S.mul h.v pB2d))
  have pYd := (S.sub (S.mul h.keys.c pWd) (S.mul h.keys.e pUd))
  have pomega := (S.add (S.mul (S.mul pW (S.add (S.add h.keys.r0 (S.mul h.keys.r1 pQ)) (S.mul h.keys.r2 pK))) pUd) (S.mul (S.mul pU (S.add (S.add h.keys.s0 (S.mul h.keys.s1 pQ)) (S.mul h.keys.s2 pK))) pWd))
  have pn0 := (S.add (S.mul pou pUd) (S.mul pow pWd))
  have ppole := (S.sub (S.mul h.keys.d (S.sub ptodd (S.mul (S.mul pQ pK) h.A))) (S.mul pY (S.sub (S.add h.keys.t0 (S.mul (S.mul h.keys.g h.keys.m) pK)) (S.mul (S.mul pQ pK) h.b))))
  have pcommon := (S.add (S.add (S.mul pK pomega) (S.mul (S.sub (S.mul (S.mul h.keys.gamma h.A) pK) pshift) pn0)) (S.mul (S.mul (S.mul (S.mul pQ pK) pshift) h.Ad) h.keys.nu))
  have pscore := (S.sub (S.mul (S.mul (S.mul pQ (S.mul pK pK)) pD) (S.add (S.mul (S.mul pleft pright) h.Hd) (S.mul (S.mul (S.mul (S.mul S.one h.elev) h.V) h.ro) (S.add pleft pright)))) (S.mul (S.mul (S.add (S.mul (S.mul S.two pD) pcommon) (S.mul (S.mul (S.mul S.two pK) pYd) ppole)) pleft) pright))
  cases o
  · exact pturn
  · exact pgauge
  · exact pscore

end Whole77.Broad
