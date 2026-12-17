import Quartic77.Upper.Chord.WData
import Quartic77.Model.Inverse

/-! # Chart and transport equation on the extended rectangle -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
set_option exponentiation.threshold 512

def u (x : ℝ) := 32 * (x - (Input.xi:ℝ))
def v (y : ℝ) := 100 * (y + (Input.d:ℝ))

theorem inputs_ok (x y : ℝ) (i : Slot) :
    (boxes i).Within (u x) (v y) (inputs x y i) := by
  have h := enclosed i
  cases i
  case x =>
    change |(Proposal.xi:ℝ) - (M:ℝ)*(Input.xi:ℝ)| ≤ 2 at h
    simp only [Box.Within,boxes,Bi.eval,Tangency.IntPoly.eval,mul_zero,add_zero,inputs,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [show (Proposal.xi:ℝ)+u x*(3125*10^375)-(M:ℝ)*x =
      (Proposal.xi:ℝ)-(M:ℝ)*(Input.xi:ℝ) by rw [u,Mval]; ring]
    exact h
  case y =>
    change |(↑(-Proposal.d):ℝ) - (M:ℝ)*(↑(-Input.d):ℝ)| ≤ 2 at h
    simp only [Box.Within,boxes,Bi.eval,Tangency.IntPoly.eval,mul_zero,add_zero,inputs,
      Int.cast_pow, Int.cast_ofNat]
    rw [show (↑(-Proposal.d):ℝ)+v y*10^378-(M:ℝ)*y =
      (↑(-Proposal.d):ℝ)-(M:ℝ)*(↑(-Input.d):ℝ) by rw [Rat.cast_neg,v,Mval]; ring]
    exact h
  all_goals exact Box.const_ok h

def P (x y : ℝ) := primitive.eval (u x) (v y)/(M:ℝ)
def Dx (x y : ℝ) := px.data.eval (u x) (v y)/(M:ℝ)
def Dy (x y : ℝ) := py.data.eval (u x) (v y)/(M:ℝ)
theorem primitive_deriv {x y : ℝ → ℝ} {a b s : ℝ}
    (hx : HasDerivAt x a s) (hy : HasDerivAt y b s) :
    HasDerivAt (fun t => P (x t) (y t)) (a*Dx (x s) (y s) + b*Dy (x s) (y s)) s := by
  have hu : HasDerivAt (fun t => u (x t)) (32*a) s :=
    (hx.sub_const (Input.xi : ℝ)).const_mul (32)
  have hv : HasDerivAt (fun t => v (y t)) (100*b) s :=
    (hy.add_const (Input.d : ℝ)).const_mul (100)
  apply ((Bi.deriv primitive hu hv).div_const (M:ℝ)).congr_deriv
  simp only [Dx,Dy,px,py,Box.ofData,Bi.scale_eval,Int.cast_ofNat]
  ring

def defect (x y : ℝ) := real Word.X x y * Dx x y - real Word.Y x y * Dy x y - real Word.F x y

def Near (x y : ℝ) := |u x| ≤ 1 ∧ |v y| ≤ 1

variable {x y : ℝ}

theorem Near.residual (h : Near x y) :
    residual.Within (u x) (v y) (defect x y) := by
  have hs (w : Word) : (w.boxes boxes).Within (u x) (v y) (real w x y) :=
    Word.sound h.1 h.2 (inputs_ok x y) w
  have hx : px.Within (u x) (v y) (Dx x y) := Box.ofData_ok _ _ _
  have hy : py.Within (u x) (v y) (Dy x y) := Box.ofData_ok _ _ _
  exact (((hs .X).prod hx h.1 h.2).minus ((hs .Y).prod hy h.1 h.2)).minus (hs .F)

private def dev (w : Word) (n a b : ℤ) :=
  (Box.times (2*n) (w.boxes boxes)).minus (Box.int (a+b))

private def check (w : Word) (n a b : ℤ) : Prop :=
  Bi.weight 1 (dev w n a b).data + (dev w n a b).err < M*(b-a)

private instance (w : Word) (n a b : ℤ) : Decidable (check w n a b) := by
  unfold check
  infer_instance

private theorem range (h : Near x y) (w : Word) (n a b : ℤ)
    (hc : check w n a b) :
    (a:ℝ) < n*real w x y ∧ (n:ℝ)*real w x y < b := by
  have hs := ((Word.sound h.1 h.2 (inputs_ok x y) w).times (2*n)).minus
    (Box.int_ok (a+b) (u x) (v y))
  have hp := hs.weighted 1 (by norm_num) (by simpa using h.1) (by simpa using h.2)
  have he : (↑(Bi.weight 1 (dev w n a b).data + (dev w n a b).err):ℝ) <
      (M:ℝ) * ((b:ℝ)-a) := by exact_mod_cast hc
  have hh := abs_lt.mp (lt_of_mul_lt_mul_left (hp.trans_lt he) Mreal.le)
  push_cast at hh
  change -((b:ℝ)-a) < 2*(n:ℝ)*real w x y-((a:ℝ)+b) ∧
    2*(n:ℝ)*real w x y-((a:ℝ)+b) < b-a at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem Near.chart (h : Near x y) :
    0 < Q x y ∧ 0 < K x y ∧ 1/10 < D x y ∧ D x y < 2/5 ∧ 100 < Ry x y := by
  have a := range h .Q 1 0 1 (by decide +kernel)
  have b := range h .K 1 0 1 (by decide +kernel)
  have g := range h .D 100 10 40 (by decide +kernel)
  have t := range h .Ry 1 100 750 (by decide +kernel)
  rw [wordQ] at a; rw [wordK] at b; rw [wordD] at g
  unfold Ry
  push_cast at a b g t
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [a.1,b.1,g.1,g.2,t.1]

theorem Near.fy (h : Near x y) : 1/2 < Fy x y := by
  have hv := range h (.sub (.times 2 .Ry) (.times 2789 .D)) 1 0 500 (by decide +kernel)
  change (↑(0:ℤ):ℝ) < (↑(1:ℤ):ℝ)*((↑(2:ℤ):ℝ)*Ry x y - (↑(2789:ℤ):ℝ)*real .D x y) ∧ _ at hv
  rw [wordD] at hv
  push_cast at hv
  have hp := h.chart.2.2.1
  rw [Fy,lt_div_iff₀ (by linarith : 0 < 2789*D x y)]
  linarith only [hv.1]

theorem Near.X (h : Near x y) : 1 < real Word.X x y := by
  rw [wordX]
  obtain ⟨_,_,h₁,_,h₂⟩ := h.chart
  nlinarith

theorem v_wall : v wall = 0 := by
  change 100 * (-(Input.d:ℝ) + (Input.d:ℝ)) = 0
  ring

def rad : ℝ := 31/1000
def Yrad : ℝ := 10*rad^2
theorem rad_pos : 0 < rad := by norm_num [rad]
theorem rad2 : Yrad = 10*rad^2 := rfl

def band := Ioo (0:ℝ) (rad^2)
def Patch (x y : ℝ) := |x-ξ| ≤ rad ∧ |y-wall| ≤ Yrad

theorem Patch.near (h : Patch x y) : Near x y := by
  have hu : u x = 32*(x-ξ) := rfl
  have hv : v y = 100*(y-wall) := by rw [v,wall,sub_neg_eq_add]; rfl
  unfold Near
  rw [hu,hv,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<32),abs_of_pos (by norm_num : (0:ℝ)<100)]
  have hl := h.1
  have hr := h.2
  unfold rad at hl
  unfold Yrad rad at hr
  constructor <;> linarith only [hl,hr]

theorem patch_wall (hx : |x-ξ| ≤ rad) : Patch x wall :=
  ⟨hx,by rw [sub_self,abs_zero]; unfold Yrad; positivity⟩

theorem Patch.horiz (hp : Patch x y) : HasDerivAt (fun t => F t y) (Fx x y) x := by
  obtain ⟨hq,hk,_⟩ := hp.near.chart
  simpa using F_deriv (hasDerivAt_id' x) (hasDerivAt_const x y) hq.ne' hk.ne'

theorem Patch.vert (hp : Patch x y) : HasDerivAt (F x) (Fy x y) y := by
  obtain ⟨hq,hk,_⟩ := hp.near.chart
  simpa using F_deriv (hasDerivAt_const y x) (hasDerivAt_id' y) hq.ne' hk.ne'

theorem wall_deriv (hx : |x-ξ| ≤ rad) :
    HasDerivAt Contact.height (Fx x wall) x :=
  (patch_wall hx).horiz


end
end Quartic77.Chord.Wide
