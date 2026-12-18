import Quartic77.Model.Data
import Quartic77.Model.Residual

/-! # Uniform residual estimates for the concrete field on two rectangles -/

namespace Quartic77.Chord
set_option exponentiation.threshold 512
noncomputable section

def P (x y : ℝ) := Proposal.primitive.eval (u x) (v y)/(M:ℝ)
def Dx (x y : ℝ) := Proposal.px.data.eval (u x) (v y)/(M:ℝ)
def Dy (x y : ℝ) := Proposal.py.data.eval (u x) (v y)/(M:ℝ)
def real (b : Word) (x y : ℝ) := b.real (inputs x y)

theorem primitive_deriv {x y : ℝ → ℝ} {a b s : ℝ}
    (hx : HasDerivAt x a s) (hy : HasDerivAt y b s) :
    HasDerivAt (fun t => P (x t) (y t)) (a*Dx (x s) (y s) + b*Dy (x s) (y s)) s := by
  have hu : HasDerivAt (fun t => u (x t)) (10^8*a) s :=
    (hx.sub_const (Input.xi : ℝ)).const_mul (10^8)
  have hv : HasDerivAt (fun t => v (y t)) (10^15*b) s :=
    (hy.add_const (Input.d : ℝ)).const_mul (10^15)
  apply ((Bi.deriv Proposal.primitive hu hv).div_const (M:ℝ)).congr_deriv
  simp only [Dx,Dy,Proposal.px,Proposal.py,Box.ofData,Bi.scale_eval,Int.cast_pow,Int.cast_ofNat]
  ring

def defect (x y : ℝ) := real Word.X x y * Dx x y - real Word.Y x y * Dy x y - real Word.F x y

def Near (x y : ℝ) := |u x| ≤ 1 ∧ |v y| ≤ 1
def Inner (x y : ℝ) := |u x| ≤ 1/10^7 ∧ |v y| ≤ 1/10^14

variable {x y : ℝ}
theorem Inner.near (h : Inner x y) : Near x y :=
  ⟨h.1.trans (by norm_num),h.2.trans (by norm_num)⟩

theorem Near.residual (h : Near x y) :
    Proposal.residual.Within (u x) (v y) (defect x y) := by
  have hs (w : Word) : (w.boxes Proposal.boxes).Within (u x) (v y) (real w x y) :=
    Word.sound h.1 h.2 (inputs_ok x y) w
  have hx : Proposal.px.Within (u x) (v y) (Dx x y) := Box.ofData_ok _ _ _
  have hy : Proposal.py.Within (u x) (v y) (Dy x y) := Box.ofData_ok _ _ _
  exact (((hs .X).prod hx h.1 h.2).minus ((hs .Y).prod hy h.1 h.2)).minus (hs .F)

theorem Near.error (h : Near x y) : |defect x y| ≤ 1/10^166 := by
  have hh := h.residual.weighted 1 (by norm_num) (by simpa using h.1) (by simpa using h.2)
  have hj : (↑(Bi.weight 1 Proposal.residual.data + Proposal.residual.err):ℝ) ≤ 10^214 :=
    mod_cast Proposal.outer_residual
  rw [Mval] at hh
  linarith only [hh,hj]

theorem Inner.error (h : Inner x y) : |defect x y| ≤ 1/10^335 := by
  have hh := h.near.residual.weighted (10^7) (by norm_num)
    (by norm_num; linarith only [h.1]) (by norm_num; linarith only [h.2])
  have hj : (↑(Bi.weight (10^7) Proposal.residual.data + Proposal.residual.err):ℝ) ≤ 10^45 :=
    mod_cast Proposal.inner_residual
  rw [Mval] at hh
  linarith only [hh,hj]

end
end Quartic77.Chord
