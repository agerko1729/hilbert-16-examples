import Quartic75.Medium.LNData
import Quartic75.Medium.LNEnergyBase

/-! # Domains for the logarithms and the rotated plane coordinates -/
namespace Mid75.Geom
open Quartic75
noncomputable section

def u (X t : ℝ) := Aux.U (point X t).1 (point X t).2
def w (X t : ℝ) := Aux.W (point X t).1 (point X t).2
def Z (X t : ℝ) := Aux.Q (u X t) (w X t)
def L (b : Bool) (X t : ℝ) := sl (u X t) (w X t) (ep b)
def Zi (i : Bool) (X t : ℝ) := zi i (u X t) (w X t)
def Li (b i : Bool) (X t : ℝ) := li i (u X t) (w X t) (ep b)

variable {X t : ℝ} {b : Bool}

theorem ep_tiny (b : Bool) : 0 ≤ ep b ∧ ep b ≤ tiny := by
  cases b
  · exact ⟨le_refl _,tiny_pos.le⟩
  · refine ⟨eps_pos.le,eps_small.le.trans ?_⟩
    simpa only [pow_one] using pow_le_pow_of_le_one tiny_pos.le
      (tiny_small.trans (show (1/100:ℝ) ≤ 1 by norm_num)) (show 1 ≤ 100 by decide)

theorem ep_size (b : Bool) : |ep b| ≤ 1/10^6 := by
  rw [abs_of_nonneg (ep_tiny b).1]
  exact (ep_tiny b).2.trans (tiny_le 6 (by decide))

theorem a_size : |a| ≤ 34/100000 := by rw [abs_of_pos a_pos]; exact a_bounds.2.le

theorem plane (h : tile X t) :
    |(point X t).1| ≤ 12/1000 ∧ -26/100 ≤ (point X t).2 ∧ (point X t).2 ≤ -24/100 := by
  have hx := abs_le.mp (prod a_size h.1)
  have ht := abs_le.mp (prod (sq a_size) h.2)
  have hi : 3/1000 < xi ∧ xi < 1/200 := Dyadic.ChordForm.xi_range
  change |xi+a*X| ≤ _ ∧ _ ≤ -(Data.d:ℝ)-a^2*t ∧ -(Data.d:ℝ)-a^2*t ≤ _
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;>
    linarith only [hx.1,hx.2,ht.1,ht.2,hi.1,hi.2,Chart.d_bounds.1,Chart.d_bounds.2]

theorem sizes (h : tile X t) : |u X t| ≤ 11/100 ∧ |w X t| ≤ 25/100 := by
  obtain ⟨hx,hl,hu⟩ := plane h
  exact rotate hx (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem conic_range (h : tile X t) :
    9/10 ≤ Z X t ∧ Z X t ≤ 1 ∧ 15/100 ≤ L b X t ∧ L b X t ≤ 2 :=
  conics (sizes h).1 (sizes h).2 (ep_size b)

theorem range (h : tile X t) :
    9/10 ≤ Z X t ∧ Z X t ≤ 1 ∧ 1/10 ≤ L b X t ∧ L b X t ≤ 2 := by
  obtain ⟨h1,h2,h3,h4⟩ := conic_range (b:=b) h
  exact ⟨h1,h2,by linarith,h4⟩

theorem Zpos (h : tile X t) : 0 < Z X t := by linarith only [(range (b:=false) h).1]
theorem Lpos (h : tile X t) : 0 < L b X t := by linarith only [(range (b:=b) h).2.2.1]

theorem z1 (h : tile X t) : |Zi true X t| ≤ 24/1000 := by
  rw [Zi,u,w,zi_true]
  exact (prod n2 (plane h).1).trans (by norm_num)

theorem z2 (h : tile X t) : 48/100 ≤ Zi false X t ∧ Zi false X t ≤ 52/100 := by
  rw [Zi,u,w,zi_false]
  constructor <;> linarith only [(plane h).2.1,(plane h).2.2]

theorem l1 (h : tile X t) : |Li b true X t| ≤ 3 :=
  l1_size (sizes h).1 (sizes h).2 (ep_size b)

theorem zl (h : tile X t) (i : Bool) : |Zi i X t| ≤ 1 ∧ |Li b i X t| ≤ 7 :=
  ⟨zi_size (sizes h).1 (sizes h).2 i,li_size (sizes h).1 (sizes h).2 (ep_size b) i⟩

theorem F_eq (b : Bool) (X t : ℝ) :
    F b X t = Real.log (Z X t) + (Data.nu:ℝ) * Real.log (L b X t) := by
  cases b
  · simp only [F, Bool.false_eq_true, if_false, Dyadic.ChordForm.height,
      Z,L,u,w,ep,sl,zero_mul,add_zero,nu_eq]
    ring
  · simp only [F,if_true,Aux.fstar,Real.log_abs]
    rfl

theorem B_eq (b : Bool) (X t : ℝ) :
    B b X t = (Chart.T - (Real.log (Z X t) + (Data.nu:ℝ) * Real.log (L b X t))) / a^2 := by
  rw [B,F_eq]

end
end Mid75.Geom
