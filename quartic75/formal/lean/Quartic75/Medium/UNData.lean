import Quartic75.Medium.LNData
namespace Mid75.Upper
noncomputable section
open Quartic75

def point (X t : ℝ) : ℝ × ℝ := (xi+X, -(Data.d:ℝ)+t)
def tile (X t : ℝ) : Prop := (point X t).1^2 + (point X t).2^2 ≤ 76/1000

def F (b : Bool) (X t : ℝ) :=
  let x := (point X t).1
  let y := (point X t).2
  let u := Aux.U x y
  let w := Aux.W x y
  Real.log (max (91/100) (Aux.Q u w)) +
    Real.log (max (2/100) (Aux.K u w + ep b * Aux.shift u w)) / Chart.m

def B (b : Bool) (X t : ℝ) := (Chart.T - F b X t) / a^2
def P (b : Bool) (X t : ℝ) := theta b (point X t).1 (point X t).2 1 0
def V (b : Bool) (X t : ℝ) := theta b (point X t).1 (point X t).2 0 1

theorem tile_zero : tile 0 0 := by
  have hx := Dyadic.ChordForm.xi_range
  have hd := Chart.d_bounds
  unfold tile point
  dsimp only
  unfold xi
  nlinarith only [hx.1,hx.2,hd.1,hd.2]

theorem coords {X t : ℝ} (h : tile X t) : |X| ≤ 1 ∧ |t| ≤ 1 := by
  have hx := Dyadic.ChordForm.xi_range
  have hd := Chart.d_bounds
  have hu : |(point X t).1| ≤ 3/10 := abs_le.mpr (by
    unfold tile at h; constructor <;> nlinarith only [h,sq_nonneg (point X t).2])
  have hv : |(point X t).2| ≤ 3/10 := abs_le.mpr (by
    unfold tile at h; constructor <;> nlinarith only [h,sq_nonneg (point X t).1])
  unfold point xi at hu hv
  simp only [abs_le] at hu hv ⊢
  exact ⟨⟨by linarith [hx.2],by linarith [hx.1]⟩,⟨by linarith [hd.1],by linarith [hd.2]⟩⟩

end
end Mid75.Upper
