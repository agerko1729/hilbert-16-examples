import Quartic75.Full.FOLiteralAxis

/-! # Enclosures of the derived coefficients of the quartic -/
namespace Full75.Literal
open Quartic75
set_option autoImplicit false

private def AU := coeffA pBox uUBox a1Box a2Box
private def BU := coeffB pBox uUBox a1Box a2Box
private def DU := coeffD pBox uUBox a2Box
private def AW := coeffA qBox uWBox a4Box a5Box
private def BW := coeffB qBox uWBox a4Box a5Box
private def DW := coeffD qBox uWBox a5Box

def r0Box := ((y2Box.neg.sub y3Box).add BU).sub AW
def r1Box := (y3Box.sub DU).sub DW
def r2Box := y1Box.neg
def s0Box := (((y2Box.add y3Box).add y4Box).add AU).sub BW
def s1Box := (y3Box.neg.add DU).add DW
def s2Box := y1Box

theorem r0_range : Within r0Box (Data.r0:ℝ) := by
  simp only [Data.r0,Rat.cast_sub,Rat.cast_add,Rat.cast_neg]
  have hu := coeffB_range p_range uU_range a1_range a2_range p_pos
  have hw := coeffA_range q_range uW_range a4_range a5_range q_pos
  exact ((y2_range.neg.sub y3_range).add hu).sub hw

theorem r1_range : Within r1Box (Data.r1:ℝ) := by
  simp only [Data.r1,Rat.cast_sub]
  have hu := coeffD_range p_range uU_range a2_range p_pos
  have hw := coeffD_range q_range uW_range a5_range q_pos
  exact (y3_range.sub hu).sub hw

theorem r2_range : Within r2Box (Data.r2:ℝ) := by
  rw [Data.r2,Rat.cast_neg]
  exact y1_range.neg

theorem s0_range : Within s0Box (Data.s0:ℝ) := by
  simp only [Data.s0,Rat.cast_sub,Rat.cast_add]
  have hu := coeffA_range p_range uU_range a1_range a2_range p_pos
  have hw := coeffB_range q_range uW_range a4_range a5_range q_pos
  exact (((y2_range.add y3_range).add y4_range).add hu).sub hw

theorem s1_range : Within s1Box (Data.s1:ℝ) := by
  simp only [Data.s1,Rat.cast_add,Rat.cast_neg]
  have hu := coeffD_range p_range uU_range a2_range p_pos
  have hw := coeffD_range q_range uW_range a5_range q_pos
  exact (y3_range.neg.add hu).add hw

theorem s2_range : Within s2Box (Data.s2:ℝ) := y1_range

end Full75.Literal
