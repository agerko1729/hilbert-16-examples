import Quartic77.Upper.Detect.Basics
import Quartic77.Upper.TauForm

/-! Uniform difference bounds for expressions in the two regular forms. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open Full77.Touch (Duo)
open Tau (Term Extra)
open Chord (Box)
local notation "Λ" => Chord.M
set_option maxHeartbeats 800000

def modest (i : Extra) : Prop := |Term.read (Tau.enc i)|+(Tau.enc i).err ≤ Λ*100000
  deriving Decidable
theorem pin (i : Extra) : modest i := by
  cases i
  case base j => cases j <;> decide +kernel
  all_goals decide +kernel

theorem boundNum (i : Extra) (k : Bool) : |Tau.num k i| ≤ 10^5 := by
  have hi := Tau.numbers i k
  rw [Box.Within,Term.read_eq,abs_sub_comm] at hi
  have ha : |(Term.read (Tau.enc i):ℝ)|+(Tau.enc i).err ≤ (Λ:ℝ)*100000 := by
    have he := pin i
    unfold modest at he
    exact_mod_cast he
  have hb := abs_sub_abs_le_abs_sub ((Λ:ℝ)*Tau.num k i) (Term.read (Tau.enc i):ℝ)
  rw [abs_mul,abs_of_pos Chord.Mreal] at hb
  apply le_of_mul_le_mul_left _ Chord.Mreal
  linarith only [hi,ha,hb]

variable {δ : ℝ}
theorem numDuo (i : Extra) (k k' : Bool) (hd : eps ≤ δ) :
    Duo δ 5 (Tau.num k i) (Tau.num k' i) := by
  have hp := eps_pos.le.trans hd
  refine ⟨boundNum i k,boundNum i k',?_⟩
  have hb : eps ≤ 10^5*δ := hd.trans (le_mul_of_one_le_left hp (by norm_num))
  cases i
  case eps =>
    cases k <;> cases k' <;> simp only [Tau.num,Tau.step,Bool.false_eq_true,if_true,if_false,
      sub_self,abs_zero,zero_sub,sub_zero,abs_neg,abs_of_pos eps_pos] <;> linarith only [hp,hb]
  case sig =>
    cases k <;> cases k' <;> simp only [Tau.num,Tau.sig,Bool.false_eq_true,if_true,if_false,
      sub_self,abs_zero,zero_sub,sub_zero,abs_neg,abs_of_pos sigma_pos] <;> linarith only [hp,hb,sigma_le]
  all_goals simp only [Tau.num,sub_self,abs_zero];positivity

def cost : Term → ℕ
  | .extra _ | .int _ => 5
  | .x | .y => 1
  | .add u v | .sub u v => max (cost u) (cost v)+1
  | .mul u v => cost u+cost v+1
def fits : Term → Bool
  | .int i => decide (|i| ≤ 100000)
  | .extra _ | .x | .y => true
  | .add u v | .sub u v | .mul u v => fits u && fits v

structure Pair (δ x y a b : ℝ) : Prop where
  eps_le : eps ≤ δ
  hor : Duo δ 1 x a
  vert : Duo δ 1 y b
namespace Pair
variable {x y a b : ℝ} (s : Pair δ x y a b)
include s
theorem duo (t : Term) (hf : fits t) (k k' : Bool) :
    Duo δ (cost t) (t.val k x y) (t.val k' a b) := by
  induction t with
  | extra i => exact numDuo i k k' s.eps_le
  | x => exact s.hor
  | y => exact s.vert
  | int i =>
    have hi : |(i:ℝ)| ≤ 100000 := by exact_mod_cast (of_decide_eq_true hf : |i| ≤ 100000)
    exact Duo.const (eps_pos.le.trans s.eps_le) (hi.trans (by norm_num [cost]))
  | add _ _ hu hv => exact (hu (Bool.and_eq_true_iff.mp hf).1).plus (hv (Bool.and_eq_true_iff.mp hf).2)
  | sub _ _ hu hv => exact (hu (Bool.and_eq_true_iff.mp hf).1).minus (hv (Bool.and_eq_true_iff.mp hf).2)
  | mul _ _ hu hv => exact (hu (Bool.and_eq_true_iff.mp hf).1).prod (hv (Bool.and_eq_true_iff.mp hf).2)
def ok (t : Term) := fits t = true ∧ cost t ≤ 250
  deriving Decidable
theorem bound (t : Term) (ht : ok t) (k k' : Bool) :
    Duo δ 250 (t.val k x y) (t.val k' a b) := (s.duo t ht.1 k k').grow ht.2

omit s in
theorem keys : ok Tau.Q ∧ ok Tau.K ∧ ok Tau.first ∧ ok Tau.den ∧ ok Tau.nx ∧ ok Tau.ny := by decide +kernel
end Pair
end Detect

end
end Quartic77.Upper
