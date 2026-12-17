import Quartic77.Upper.Detect.WallTerm

/-! Every exterior trajectory gives a small sum of nominal whole and wall contributions. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Clear (dec dec_pos dec_le small)
open Full77.Touch (two_dec)
open Peak77.Nominal (Turns uD wD uD_cont wD_cont prim prim_diff upper minor)
local notation "d" => (Data.d:ℝ)

open Classical
def pair (F : ℝ) (j : Bool) := Classical.epsilon (fun u : ℝ×ℝ => ContactsAt j F u.1 u.2)
def corrSum (F : ℝ) (j : Bool) := minor F (pair F j).1 (pair F j).2
theorem pair_valid {F : ℝ} {j : Bool} (ha : active F j) : ContactsAt j F (pair F j).1 (pair F j).2 := by
  obtain ⟨a,b,h⟩ := exists_contacts ((lt_add_of_pos_right F (dec_pos 2000000)).trans ha)
  exact Classical.epsilon_spec (show ∃ u : ℝ×ℝ,ContactsAt j F u.1 u.2 from ⟨(a,b),h⟩)

variable {Γ : Set Plane} {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
namespace Trace
variable (p : Trace l F i k)

def term (j : Bool) := if (p.wall j).run then corrSum F j else 0
def mainTerm (a b : ℝ) := if p.ray.run then upper F a b else 0
theorem main_near {a b : ℝ} (ht : Turns F a b) :
    |p.rise+sign i*p.mainTerm a b| ≤ dec 600000 := by
  unfold mainTerm
  split_ifs with hr
  · exact (p.rising ht hr).trans (dec_le (by decide))
  rw [rise,p.ray.still hr,sub_self,mul_zero,mul_zero,add_zero,abs_zero]
  exact (dec_pos _).le

theorem term_near (j : Bool) : |p.slip j+sign i*p.term j| ≤ dec 600000 := by
  unfold term
  split_ifs with hr
  · exact (p.slipping (pair_valid (p.used hr).1) hr).trans (dec_le (by decide))
  rw [slip,(p.wall j).still hr,sub_self,mul_zero,add_zero,abs_zero]
  exact (dec_pos _).le

theorem scalar {a b : ℝ} (ht : Turns F a b) :
    |p.mainTerm a b+p.term false+p.term true| ≤ 1/Center77.G := by
  have h₁ := abs_le.mp (p.main_near ht)
  have h₂ := abs_le.mp (p.term_near true)
  have h₃ := abs_le.mp (p.term_near false)
  have h₄ := abs_le.mp p.balance
  have h₅ : 10^1*dec 600000 ≤ dec 50000 := small (by decide)
  have hh : |sign i*(p.mainTerm a b+p.term false+p.term true)| ≤ dec 50000 := by
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅,dec_pos 600000]
  rw [abs_mul,sign_abs,one_mul,dec_inv] at hh
  exact hh
end Trace
end Detect

end
end Quartic77.Upper
