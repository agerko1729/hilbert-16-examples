import Quartic75.Medium.LNEnergyDiff

/-!
# Variation of the physical gradient and Hessian on the tile

Keeping the bound on differences separate from the bound on the
values preserves enough precision to expand at the contact.
-/
namespace Mid75.Energy
open Quartic75 Geom
noncomputable section
local notation "nu" => (Data.nu:ℝ)

def gap (X t Y s : ℝ) := tiny + a*|X-Y| + a^2*|t-s|

theorem gap_nonneg (X t Y s : ℝ) : 0 ≤ gap X t Y s := by
  unfold gap
  have := tiny_pos
  have := a_pos
  positivity

theorem gap_le (X t Y s : ℝ) : gap X t Y s ≤ tiny + |X-Y| + |t-s| := by
  unfold gap
  have h : a ≤ 1 := a_bounds.2.le.trans (by norm_num)
  exact add_le_add (add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) h) _)
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ a_pos.le h))

structure Tight (d C E x y : ℝ) : Prop where
  left : |x| ≤ C
  right : |y| ≤ C
  close : |x-y| ≤ E*d

namespace Tight

variable {d C E C' E' x y z w : ℝ}

theorem equal (h : |x| ≤ C) : Tight d C 0 x x := ⟨h,h,by simp⟩
theorem resize (h : Tight d C E x y) (hd : 0 ≤ d)
    (hl : |x| ≤ C') (hr : |y| ≤ C') (he : E ≤ E') : Tight d C' E' x y :=
  ⟨hl,hr,h.close.trans (mul_le_mul_of_nonneg_right he hd)⟩

theorem mono (h : Tight d C E x y) (hd : 0 ≤ d)
    (hc : C ≤ C') (he : E ≤ E') : Tight d C' E' x y :=
  h.resize hd (h.left.trans hc) (h.right.trans hc) he

theorem add (h : Tight d C E x y) (g : Tight d C' E' z w) :
    Tight d (C+C') (E+E') (x+z) (y+w) := by
  refine ⟨plus h.left g.left,plus h.right g.right,?_⟩
  rw [show x+z-(y+w)=(x-y)+(z-w) by ring,add_mul]
  exact plus h.close g.close
theorem sub (h : Tight d C E x y) (g : Tight d C' E' z w) :
    Tight d (C+C') (E+E') (x-z) (y-w) := by
  refine ⟨minus h.left g.left,minus h.right g.right,?_⟩
  rw [show x-z-(y-w)=(x-y)-(z-w) by ring,add_mul]
  exact minus h.close g.close
theorem mul (h : Tight d C E x y) (g : Tight d C' E' z w) :
    Tight d (C*C') (C*E'+E*C') (x*z) (y*w) := by
  refine ⟨prod h.left g.left,prod h.right g.right,?_⟩
  rw [show x*z-y*w=x*(z-w)+(x-y)*w by ring,
    show (C*E'+E*C')*d=C*(E'*d)+(E*d)*C' by ring]
  exact plus (prod h.left g.close) (prod h.close g.right)
theorem square (h : Tight d C E x y) : Tight d (C*C) (C*E+E*C) (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h
theorem divide (h : Tight d C E x y) (g : Tight d C' E' z w)
    (hl : 1/10 ≤ z) (hu : 1/10 ≤ w) :
    Tight d (C*10) (C*(100*E') + E*10) (x/z) (y/w) := by
  have H : Tight d 10 (100*E') z⁻¹ w⁻¹ := by
    have lo (x : ℝ) (h : 1/10 ≤ x) : |x⁻¹| ≤ 10 := by
      rw [← one_div]
      exact (Geom.divide (show |(1:ℝ)| ≤ 1 by norm_num) h (by norm_num)).trans (by norm_num)
    refine ⟨lo z hl,lo w hu,?_⟩
    rw [show z⁻¹-w⁻¹=(w-z)*(z⁻¹*w⁻¹) by
      have hz : z ≠ 0 := by linarith only [hl]
      have hw : w ≠ 0 := by linarith only [hu]
      field_simp]
    have ht : |w-z| ≤ E'*d := by rw [abs_sub_comm]; exact g.close
    exact (prod ht (prod (lo z hl) (lo w hu))).trans_eq (by ring)
  simpa only [div_eq_mul_inv] using h.mul H

end Tight

variable {b b' : Bool} {X t Y s : ℝ}

private theorem affine (h : tile X t) (h' : tile Y s) :
    Tight (gap X t Y s) (11/100) 2 (u X t) (u Y s) ∧
    Tight (gap X t Y s) (25/100) 2 (w X t) (w Y s) ∧
    Tight (gap X t Y s) 1 1 (ep b) (ep b') := by
  let d := gap X t Y s
  have hd := gap_nonneg X t Y s
  have h1 : 0 ≤ a*|X-Y| := mul_nonneg a_pos.le (abs_nonneg _)
  have h2 : 0 ≤ a^2*|t-s| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have A : Tight d (12/1000) 1 (point X t).1 (point Y s).1 := by
    refine ⟨(plane h).1,(plane h').1,?_⟩
    change |xi+a*X-(xi+a*Y)| ≤ _
    rw [show xi+a*X-(xi+a*Y)=a*(X-Y) by ring,abs_mul,abs_of_pos a_pos]
    unfold d gap
    linarith only [tiny_pos,h2]
  have B : Tight d (26/100) 1 (point X t).2 (point Y s).2 := by
    have prep {X t} (h : tile X t) : |(point X t).2| ≤ 26/100 :=
      abs_le.mpr ⟨by linarith only [(plane h).2.1],by linarith only [(plane h).2.2]⟩
    refine ⟨prep h,prep h',?_⟩
    rw [show (point X t).2-(point Y s).2=-(a^2*(t-s)) by simp only [point]; ring,
      abs_neg,abs_mul,abs_of_nonneg (sq_nonneg a)]
    unfold d gap
    linarith only [tiny_pos,h1]
  have hc := Tight.equal (d:=d) cc
  have he := Tight.equal (d:=d) ec
  refine ⟨((hc.mul A).sub (he.mul B)).mono hd (by norm_num) (by norm_num),
    ((he.mul A).add (hc.mul B)).mono hd (by norm_num) (by norm_num),?_⟩
  refine ⟨(ep_size b).trans (by norm_num),(ep_size b').trans (by norm_num),?_⟩
  rw [abs_le]
  unfold gap
  obtain ⟨hl,hu⟩ := ep_tiny b
  obtain ⟨hl',hu'⟩ := ep_tiny b'
  constructor <;> linarith only [hl,hu,hl',hu',h1,h2]

theorem conic_pair (h : tile X t) (h' : tile Y s) :
    Tight (gap X t Y s) 1 2 (Z X t) (Z Y s) ∧
    Tight (gap X t Y s) 2 500 (L b X t) (L b' Y s) := by
  let d := gap X t Y s
  have hd := gap_nonneg X t Y s
  obtain ⟨hu,hw,he⟩ := affine (b:=b) (b':=b') h h'
  have one := Tight.equal (d:=d) (show |(1:ℝ)| ≤ 1 by norm_num)
  have z := (one.sub hu.square).sub hw.square
  have k := (one.sub ((Tight.equal pc).mul hu.square)).sub ((Tight.equal qc).mul hw.square)
  have r := ((Tight.equal uU).mul hu).add ((Tight.equal uW).mul hw)
  have Zs {X t} (h : tile X t) : |Z X t| ≤ 1 := by
    rw [abs_of_pos (Zpos h)]
    exact (range (b:=false) h).2.1
  have Ls {b X t} (h : tile X t) : |L b X t| ≤ 2 := by
    rw [abs_of_pos (Lpos h)]
    exact (range (b:=b) h).2.2.2
  exact ⟨z.resize hd (Zs h) (Zs h') (by norm_num),
    (k.add (he.mul r)).resize hd (Ls h) (Ls h') (by norm_num)⟩

private theorem slope_pair (h : tile X t) (h' : tile Y s) (i : Bool) :
    Tight (gap X t Y s) 10 300 (S i X t) (S i Y s) ∧
    Tight (gap X t Y s) 70 360000 (N b i X t) (N b' i Y s) := by
  let d := gap X t Y s
  have hd := gap_nonneg X t Y s
  obtain ⟨hu,hw,he⟩ := affine (b:=b) (b':=b') h h'
  obtain ⟨hz,hk⟩ := conic_pair (b:=b) (b':=b') h h'
  obtain ⟨hZ,_,hK,_⟩ := range (b:=b) h
  obtain ⟨hZ',_,hK',_⟩ := range (b:=b') h'
  have hi := Tight.equal (d:=d) (vi_size i)
  have hj := Tight.equal (d:=d) (vj_size i)
  have c := Tight.equal (d:=d) n2
  have zi : Tight d 1 10 (Zi i X t) (Zi i Y s) :=
    (c.mul ((hu.mul hi).add (hw.mul hj))).mono hd (by norm_num) (by norm_num)
  have k := c.mul ((((Tight.equal pc).mul hu).mul hi).add (((Tight.equal qc).mul hw).mul hj))
  have r := Tight.equal (d:=d) (shift_size (vi_size i) (vj_size i))
  have li : Tight d 7 300 (Li b i X t) (Li b' i Y s) :=
    (k.add (he.mul r)).resize hd (zl h i).2 (zl h' i).2 (by norm_num)
  exact ⟨(zi.divide hz (by linarith only [hZ]) (by linarith only [hZ'])).mono hd
      (by norm_num) (by norm_num),
    (li.divide hk hK hK').mono hd (by norm_num) (by norm_num)⟩

theorem Fgrad_pair (h : tile X t) (h' : tile Y s) (i : Bool) :
    Tight (gap X t Y s) 11 1100 (Fgrad b i X t) (Fgrad b' i Y s) := by
  obtain ⟨hz,hl⟩ := slope_pair (b:=b) (b':=b') h h' i
  exact (hz.add ((Tight.equal nc).mul hl)).mono (gap_nonneg _ _ _ _) (by norm_num) (by norm_num)

theorem curve_pair (h : tile X t) (h' : tile Y s) (i j : Bool) :
    Tight (gap X t Y s) 151 200000 (curvature b i j X t) (curvature b' i j Y s) := by
  obtain ⟨hi,gi⟩ := slope_pair (b:=b) (b':=b') h h' i
  obtain ⟨hj,gj⟩ := slope_pair (b:=b) (b':=b') h h' j
  obtain ⟨hz,hk⟩ := conic_pair (b:=b) (b':=b') h h'
  obtain ⟨hZ,_,hK,_⟩ := range (b:=b) h
  obtain ⟨hZ',_,hK',_⟩ := range (b:=b') h'
  have hZij := (Tight.equal (zij_size i j)).divide hz (by linarith only [hZ]) (by linarith only [hZ'])
  have hKij := (Tight.equal (lij_size i j)).divide hk hK hK'
  exact (((hi.mul hj).sub hZij).add ((Tight.equal nc).mul ((gi.mul gj).sub hKij))).mono
    (gap_nonneg _ _ _ _) (by norm_num) (by norm_num)

end
end Mid75.Energy
