import Quartic77.Macro.PackedMul

/-! # Recovering coefficients and their exact mass after cancellation -/
namespace Low77.Packed
open MidChord.Poly hiding S
open Full77
set_option autoImplicit false

def head (v : ℤ) := v - B*Pack.digit slots v
def unpack : ℕ → ℤ → P
  | 0, _ => []
  | n+1, v => if v=0 then [] else head v :: unpack n (Pack.digit slots v)

namespace Model

def decode (a : Model) := unpack a.len a.code
def poly (p : P) (e : ℤ) : Model := ⟨atZ p B,p.length,wt p,e⟩
def localize (a : Model) := if 4*a.mass < B then poly a.decode a.err else a
def sharp (a : Model) := (localize a).size

noncomputable section
variable {x t : ℝ} {a : Model} {p : P}

private theorem digit (c z : ℤ) (h : 4*|c| < B) : Pack.digit slots (c+B*z) = z := by
  have hb : 0 < B := Pack.unit_pos slots
  change (c+B*z+B/2)/B = z
  rw [show c+B*z+B/2 = c+B/2+z*B by ring,Int.add_mul_ediv_right _ _ hb.ne']
  have hl := neg_abs_le c
  have hu := le_abs_self c
  rw [Int.ediv_eq_zero_of_lt (show 0 ≤ c+B/2 by omega) (by omega),zero_add]

theorem unpack_ev (n : ℕ) (p : P) (hl : p.length ≤ n) (hp : 4*wt p < B) (t : ℝ) :
    ev (unpack n (atZ p B)) t = ev p t := by
  induction n generalizing p with
  | zero =>
    have he : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [he,unpack]
  | succ n ih =>
    by_cases h : atZ p B = 0
    · have hv := (Pack.trim slots 0 p hp (show 2*|atZ p B| ≤ Pack.unit (slots*0) by
        rw [h,abs_zero,mul_zero]; exact (Pack.unit_pos _).le)).1 t
      rw [unpack,if_pos h]
      simpa only [List.take_zero] using hv
    · rw [unpack,if_neg h]
      cases p with
      | nil => exact False.elim (h rfl)
      | cons c p =>
        rw [wt_cons] at hp
        have hd := digit c (atZ p B) (by linarith only [hp,wt_nn p])
        have he : head (atZ (c::p) B) = c := by rw [head,atZ,hd,add_sub_cancel_right]
        rw [ev,ev,he,atZ,hd,ih p (Nat.le_of_succ_le_succ hl) (by linarith only [hp,abs_nonneg c])]

theorem Fits.decoded (h : Fits t a x) (hw : 4*a.mass < B) :
    |(S:ℝ)*x - ev a.decode t| ≤ a.err := by
  obtain ⟨p,h⟩ := h
  rw [decode,←h.code,unpack_ev a.len p h.len
    ((mul_le_mul_of_nonneg_left h.mass (by norm_num)).trans_lt hw)]
  exact h.err

theorem Fits.poly {e : ℤ} (h : |(S:ℝ)*x-ev p t| ≤ e) : Fits t (poly p e) x :=
  ⟨p,rfl,le_rfl,le_rfl,h⟩

theorem Fits.localize (h : Fits t a x) : Fits t a.localize x := by
  unfold Model.localize
  split_ifs with hw
  · exact Fits.poly (h.decoded hw)
  · exact h

theorem Fits.sharp (h : Fits t a x) (ht : |t| ≤ 1) : |(S:ℝ)*x| ≤ a.sharp := by
  obtain ⟨p,h⟩ := h.localize
  exact h.size ht

def approx (p : P) (t : ℝ) := ev p t/S

theorem Fits.approx (p : P) : Fits t (Model.poly p 0) (Model.approx p t) := by
  apply Fits.poly
  rw [Model.approx,mul_div_cancel₀ _ Sr.ne',sub_self,abs_zero,Int.cast_zero]

theorem Fits.loose {e : ℤ} (h : |(S:ℝ)*(x-Model.approx p t)| ≤ e) :
    Fits t (Model.poly p e) x := by
  apply Fits.poly
  simpa only [Model.approx,mul_sub,mul_div_cancel₀ _ Sr.ne'] using h

end
end Model
end Low77.Packed
