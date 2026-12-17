import Quartic75.Full.FOLiteralData
import Quartic75.Full.FOData

/-! # Rotation and tangency constants at extended precision -/
namespace Full75.Literal
open Quartic75
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Box
def num (n : ℕ) : Box := ⟨S*n,S*n⟩
def sub (a b : Box) := a.add b.neg
def sq (a : Box) := a.mul a
def quotB (a b : Box) := a.mul b.inv
def nOver (a b : Box) := a.neg.mul b.neg.inv
end Box
theorem one : Within (Box.num 1) 1 := by simpa only [Nat.cast_one,Box.num] using Within.num 1
theorem two : Within (Box.num 2) 2 := by simpa only [Nat.cast_ofNat,Box.num] using Within.num 2
theorem three : Within (Box.num 3) 3 := by simpa only [Nat.cast_ofNat,Box.num] using Within.num 3
theorem four : Within (Box.num 4) 4 := by simpa only [Nat.cast_ofNat,Box.num] using Within.num 4

def cBox := ((Box.num 1).sub tBox.sq).quotB ((Box.num 1).add tBox.sq)
def eBox := ((Box.num 2).mul tBox).quotB ((Box.num 1).add tBox.sq)
def scaleBox := (Box.num 4).mul ordinaryScaleBox.sq
def nuBox := mBox.inv

theorem c_range : Within cBox (Data.c:ℝ) := by
  simp only [Data.c,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,Rat.cast_pow]
  exact (one.sub t_range.sq).div (one.add t_range.sq) (by decide +kernel)

theorem e_range : Within eBox (Data.e:ℝ) := by
  simp only [Data.e,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,Rat.cast_pow]
  exact (two.mul t_range).div (one.add t_range.sq) (by decide +kernel)

theorem scale_range : Within scaleBox (4*a^2) := four.mul ordinaryScale_range.sq
theorem nu_range : Within nuBox Chart.m⁻¹ := m_range.inv (by decide +kernel)

def axisU (n : Box) := (cBox.mul n).sub (eBox.mul dBox.neg)
def axisW (n : Box) := (eBox.mul n).add (cBox.mul dBox.neg)
def test (n : Box) :=
  let u := (axisU n).sq
  let w := (axisW n).sq
  let Q := ((Box.num 1).sub u).sub w
  let K := ((Box.num 1).sub (pBox.mul u)).sub (qBox.mul w)
  let v := (pBox.mul cBox.sq).add (qBox.mul eBox.sq)
  let b := (((qBox.sub pBox).mul cBox).mul eBox).mul dBox
  (Q.mul (b.sub (v.mul n))).sub ((mBox.mul n).mul K)

private lemma tested {n : Box} {x : ℝ} (h : Within n x) : Within (test n) (Dyadic.Contact.R x) := by
  have u := ((c_range.mul h).sub (e_range.mul d_range.neg)).sq
  have w := ((e_range.mul h).add (c_range.mul d_range.neg)).sq
  have q' := (one.sub u).sub w
  have k' := (one.sub (p_range.mul u)).sub (q_range.mul w)
  have v := (p_range.mul c_range.sq).add (q_range.mul e_range.sq)
  have b := (((q_range.sub p_range).mul c_range).mul e_range).mul d_range
  exact (q'.mul (b.sub (v.mul h))).sub ((m_range.mul h).mul k')

def xiCenter : ℤ :=
  1963256962186800800521817694936576887957022217165887505967458737877804072089851537691638536621550134754951788305978599370270598657371669668863784948833599112619003216958242154027658571372261846723745047210420725213539275982633799472028412550830902294568880423377695710076696898693814197027194647975436520277955385425517030468769343656657729630173413885517658605871769993179672294552289439360917848530889010921918058160511837664053633543482888249993171493787170947958788084886224505096116327350886111332955873626388818064034340418631641168305153946884169009179557360149548738070598879774026781466437806597424612040239444388875620864868367111715535632156361299786830605632798557856940129285555887505957909156148827772055016409521197346663356635116194293738389934408952938
def lo := xiCenter-2^40
def hi := xiCenter+2^40
def xiBox : Box := ⟨lo,hi⟩
def U0Box := axisU xiBox
def W0Box := axisW xiBox

theorem xi_range : Within xiBox xi := by
  have hl := (tested (Within.point lo)).pos (by decide +kernel)
  have hu := (tested (Within.point hi)).negative (by decide +kernel)
  have hv : (0:ℤ) ≤ lo ∧ lo < hi ∧ 200*hi ≤ S := by decide +kernel
  have h₁ := div_nonneg (show (0:ℝ) ≤ lo by exact_mod_cast hv.1) S_pos.le
  have h₂ := div_lt_div_of_pos_right (Int.cast_lt.mpr hv.2.1 : (lo:ℝ) < hi) S_pos
  have h₃ : (hi:ℝ)/S ≤ 1/200 := by
    apply (div_le_iff₀ S_pos).mpr
    have hh : (200:ℝ)*hi ≤ S := by exact_mod_cast hv.2.2
    linarith only [hh]
  obtain ⟨v,hm,hq,hk,_,he,_⟩ := Dyadic.Contact.bracket h₁ h₂ h₃ hl hu
  rw [Dyadic.Contact.xi_unique v hq hk he] at hm
  change (lo:ℝ) ≤ (S:ℝ)*xi ∧ (S:ℝ)*xi ≤ hi
  rw [mul_comm (S:ℝ)]
  exact ⟨(div_le_iff₀ S_pos).mp hm.1.le,(le_div_iff₀ S_pos).mp hm.2.le⟩

theorem U0_range : Within U0Box U0 := (c_range.mul xi_range).sub (e_range.mul d_range.neg)
theorem W0_range : Within W0Box W0 := (e_range.mul xi_range).add (c_range.mul d_range.neg)

end Full75.Literal
