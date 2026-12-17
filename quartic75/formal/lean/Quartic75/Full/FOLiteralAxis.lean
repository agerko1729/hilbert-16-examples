import Quartic75.Full.FOLiteralRoot

/-! # Dyadic arithmetic for the two axis corrections -/
namespace Full75.Literal
open Quartic75
set_option autoImplicit false
set_option maxRecDepth 12000

def stepB := mBox.sub (Box.num 1)
def highB := mBox.add ((Box.num 3).quotB (Box.num 2))
def lowerB (k : Box) := k.mul (mBox.add (Box.num 1))
def turnB (k : Box) := (mBox.mul (k.sub (Box.num 1))).quotB (lowerB k)
def bodyB (k b f : Box) := (mBox.mul b).add ((turnB k).mul (highB.mul f))
def endB (k a b f : Box) := (stepB.mul a).add ((turnB k).mul (bodyB k b f))
def uUBox := (y5Box.mul stepB).quotB (endB pBox a0Box a1Box a2Box)
def uWBox := (y6Box.mul stepB).nOver (endB qBox a3Box a4Box a5Box)

variable {k a b f u : Box} {x y z w v : ℚ}

theorem step_range : Within stepB ((Data.m:ℝ)-1) := m_range.sub one
theorem high_range : Within highB ((Data.m:ℝ)+3/2) := m_range.add (three.div two (by decide +kernel))

private lemma lower_range (h : Within k (x:ℝ)) : Within (lowerB k) ((x:ℝ)*((Data.m:ℝ)+1)) :=
  h.mul (m_range.add one)

private lemma turn_range (h : Within k (x:ℝ)) (hh : 0 < (lowerB k).lo) :
    Within (turnB k) (Data.axisT x:ℝ) := by
  simp only [Data.axisT,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one]
  exact (m_range.mul (h.sub one)).div (lower_range h) hh

private lemma body_range (h : Within k (x:ℝ)) (hb : Within b (z:ℝ)) (hf : Within f (w:ℝ))
    (hh : 0 < (lowerB k).lo) :
    Within (bodyB k b f) ((Data.m:ℝ)*z+(Data.axisT x:ℝ)*(((Data.m:ℝ)+3/2)*w)) :=
  (m_range.mul hb).add ((turn_range h hh).mul (high_range.mul hf))

private lemma end_range (h : Within k (x:ℝ)) (ha : Within a (y:ℝ)) (hb : Within b (z:ℝ))
    (hf : Within f (w:ℝ)) (hh : 0 < (lowerB k).lo) :
    Within (endB k a b f) (Data.axisE x y z w:ℝ) := by
  simp only [Data.axisE,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
  exact (step_range.mul ha).add ((turn_range h hh).mul (body_range h hb hf hh))

theorem p_pos : 0 < (lowerB pBox).lo := by decide +kernel
theorem q_pos : 0 < (lowerB qBox).lo := by decide +kernel

theorem uU_range : Within uUBox (Data.uU:ℝ) := by
  have hu := end_range p_range a0_range a1_range a2_range p_pos
  simp only [Data.uU,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  exact (y5_range.mul step_range).div hu (by decide +kernel)

theorem uW_range : Within uWBox (Data.uW:ℝ) := by
  have hw := end_range q_range a3_range a4_range a5_range q_pos
  simp only [Data.uW,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one]
  exact (y6_range.mul step_range).ndiv hw (by decide +kernel)

def centerB (k u b f : Box) := (u.quotB (lowerB k)).mul (bodyB k b f)
def denomB := (Box.num 2).mul stepB
def coeffA (k u b f : Box) := ((mBox.sub (Box.num 2)).mul (centerB k u b f)).quotB denomB
def coeffB (k u b f : Box) := (mBox.neg.mul (centerB k u b f)).quotB denomB
def coeffD (k u f : Box) := ((u.quotB (lowerB k)).mul (highB.mul f)).quotB (Box.num 2)

private lemma center_range (h : Within k (x:ℝ)) (hu : Within u (v:ℝ)) (hb : Within b (z:ℝ))
    (hf : Within f (w:ℝ)) (hh : 0 < (lowerB k).lo) :
    Within (centerB k u b f) (Data.axisC x v z w:ℝ) := by
  simp only [Data.axisC,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
  exact (hu.div (lower_range h) hh).mul (body_range h hb hf hh)

private lemma denom_pos : 0 < denomB.lo := by decide +kernel

theorem coeffA_range (h : Within k (x:ℝ)) (hu : Within u (v:ℝ)) (hb : Within b (z:ℝ))
    (hf : Within f (w:ℝ)) (hh : 0 < (lowerB k).lo) :
    Within (coeffA k u b f) (Data.axisA x v z w:ℝ) := by
  simp only [Data.axisA,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat]
  exact ((m_range.sub two).mul (center_range h hu hb hf hh)).div (two.mul step_range) denom_pos

theorem coeffB_range (h : Within k (x:ℝ)) (hu : Within u (v:ℝ)) (hb : Within b (z:ℝ))
    (hf : Within f (w:ℝ)) (hh : 0 < (lowerB k).lo) :
    Within (coeffB k u b f) (Data.axisB x v z w:ℝ) := by
  simp only [Data.axisB,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat]
  exact (m_range.neg.mul (center_range h hu hb hf hh)).div (two.mul step_range) denom_pos

theorem coeffD_range (h : Within k (x:ℝ)) (hu : Within u (v:ℝ)) (hf : Within f (w:ℝ))
    (hh : 0 < (lowerB k).lo) : Within (coeffD k u f) (Data.axisD x v w:ℝ) := by
  simp only [Data.axisD,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
  exact ((hu.div (lower_range h) hh).mul (high_range.mul hf)).div two (by decide +kernel)

end Full75.Literal
