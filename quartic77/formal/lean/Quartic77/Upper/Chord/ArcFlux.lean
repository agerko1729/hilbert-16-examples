import Quartic77.Upper.Chord.ArcBox

/-! # Clearing denominators in a one-dimensional wall estimate -/
namespace Low77.Arc
open Quartic77.Packed Fine Fractions Fractions.High
variable {g : Grid} {n : ℕ} {u x : ℝ} {a : Code g}

def calcDen (n : ℕ) (a : Code g) :=
  let q := calcQ n a
  (dyad g n (EI true)-a)*(q*q)

def calcNum (n : ℕ) (a : Code g) :=
  let b := dyad g n
  let q := calcQ n a
  let d := b (EI true)-a
  let a' := a.factor 2
  let f := b y4I*(q*q) + b l0I*(b Z0I+a*a) + a'*b (subI l1I gI)
  let h := b (((numI 2).mul rootI).mul l3I) - a'*b (subI l2I (mI.mul slI))
  d*(f+h*q) - b (subI srI slI)*(q*q)

theorem calcDen_fit (n : ℕ) (ha : Fits 0 u a x) (hu : |u| ≤ 1) :
    Fits 0 u (calcDen n a) (denW x) := by
  have q := calcQ_fit n ha hu
  rw [denW,pow_two]
  exact ((dyad_fit g n u (EF true)).sub ha).mul (q.mul q (by norm_num) hu) (by norm_num) hu

theorem calcNum_fit (n : ℕ) (ha : Fits 0 u a x) (hu : |u| ≤ 1) :
    Fits 0 u (calcNum n a) (numW x) := by
  have hv : |(0:ℝ)| ≤ 1 := by norm_num
  have box {w : _root_.Dyadic.Box} {y : ℝ} (h : Fine.Fit w y) := dyad_fit g n u h
  have mul {p q : Code g} {t y : ℝ} (h : Fits 0 u p t) (h' : Fits 0 u q y) := h.mul h' hv hu
  have q := calcQ_fit n ha hu
  have d := (box (EF true)).sub ha
  have h := ha.factor 2
  rw [Int.cast_ofNat] at h
  have f := ((mul (box y4F) (mul q q)).add
    (mul (box l0F) ((box Z0F).add (mul ha ha)))).add (mul h (box (l1F.sub gF)))
  have e := (box ((twoF.mul rootF).mul l3F)).sub (mul h (box (l2F.sub (mF.mul slF))))
  simp only [numW,v0,v1,v2,v3,v4,pow_two]
  exact (mul d (f.add (mul e q))).sub (mul (box (srF.sub slF)) (mul q q))

def lead (p : Line) := p.headD 0
def pointI (n : ℕ) (p : Line) := intI (lead p) (lead p) (2^n)
def valueI (a : _root_.Dyadic.Box) (b : Cert.Logs) := subI (Cert.smoothI a b true) (divI gI (QI a))

theorem lin_point (n : ℕ) (p : Line) : Fit (pointI n p) (lin n p 0) := by
  have he : lin n p 0 = (lead p:ℝ)/2^n := by cases p <;> simp [lin,lead,Quartic77.Tangency.IntPoly.eval]
  rw [he]
  apply intF _ _ _ (by positivity)
  push_cast;exact ⟨le_rfl,le_rfl⟩

theorem value_fit {q : _root_.Dyadic.Box} {l : Cert.Logs} (h : l.OK q true)
    (hq : Fit q x) : Fit (valueI q l) (wall x) :=
  (Cert.Logs.fit h hq).sub (gF.div (QF hq) h.1)

def pointOK (n b : ℕ) (p c : Line) (l : Cert.Logs) : Prop :=
  let w := pointI n p
  let q := subI (valueI w l) (pointI n c)
  l.OK w true ∧ -10^8*_root_.Dyadic.S ≤ q.lo*2^b ∧ q.hi*2^b ≤ 10^8*_root_.Dyadic.S
  deriving Decidable

theorem point_sound {b : ℕ} {p c : Line} {l : Cert.Logs} (h : pointOK n b p c l) :
    |wall (lin n p 0)-lin n c 0| ≤ 10^8/2^b := by
  let q := subI (valueI (pointI n p) l) (pointI n c)
  have hf : Fit q (wall (lin n p 0)-lin n c 0) :=
    (value_fit h.1 (lin_point n p)).sub (lin_point n c)
  have h1 : -(10:ℝ)^8*_root_.Dyadic.S ≤ (q.lo:ℝ)*2^b := by exact_mod_cast h.2.1
  have h2 : (q.hi:ℝ)*2^b ≤ (10:ℝ)^8*_root_.Dyadic.S := by exact_mod_cast h.2.2
  have hs := _root_.Dyadic.S_pos
  have ht : (0:ℝ) < 2^b := by positivity
  have ha := mul_le_mul_of_nonneg_right hf.1 ht.le
  have hb := mul_le_mul_of_nonneg_right hf.2 ht.le
  rw [abs_le,←neg_div,div_le_iff₀ ht,le_div_iff₀ ht]
  constructor <;>apply le_of_mul_le_mul_left _ hs <;> linarith only [h1,h2,ha,hb]

end Low77.Arc
