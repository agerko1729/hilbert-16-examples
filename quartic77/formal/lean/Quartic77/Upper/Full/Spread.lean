import Quartic77.Upper.Full.GridProduct
import Quartic77.Full.FOPackedInput

/-! Univariate rows embedded with zeros between successive coefficients. -/
namespace Whole77.Bivariate
open MidChord.Poly
set_option autoImplicit false

def pad (i : ℕ) (p : P) := List.replicate i 0 ++ p
theorem pad0 (p : P) : pad 0 p=p := rfl
theorem pads (i : ℕ) (p : P) : pad (i+1) p=0::pad i p := by simp [pad,List.replicate_succ]
theorem padlen (i : ℕ) (p : P) : (pad i p).length=i+p.length := by simp [pad]
theorem padcode (b i : ℕ) (p : P) : atZ (pad i p) (Full77.Pack.unit b) = Full77.Pack.unit (b*i)*atZ p (Full77.Pack.unit b) := by
  induction i with
  | zero => simp [pad0,Full77.Pack.unit]
  | succ i ih => rw [pads,atZ,ih,Nat.mul_succ,Full77.Pack.unit_add];ring
theorem padmass (l : Layout) (i j : ℕ) (p : P) : l.mass (pad i p) j = l.mass p (j+i) := by
  induction i generalizing j with
  | zero => rw [pad0,Nat.add_zero]
  | succ i ih => rw [pads,Layout.mass,abs_zero,zero_mul,zero_add,ih,show j+1+i=j+(i+1) by omega]
theorem padval {l : Layout} (t : At l) (i j : ℕ) (p : P) : t.value (pad i p) j=t.value p (j+i) := by
  induction i generalizing j with
  | zero => rw [pad0,Nat.add_zero]
  | succ i ih => rw [pads,At.value,Int.cast_zero,zero_mul,zero_add,ih,show j+1+i=j+(i+1) by omega]

def spread (l : Layout) : P → P
  | [] => []
  | a::p => a :: pad l.degree (spread l p)
theorem spread_len (l : Layout) (p : P) : (spread l p).length=p.length*l.stride := by
  induction p with
  | nil => simp [spread]
  | cons a p ih =>
    rw [spread,List.length_cons,List.length_cons,padlen,ih,Nat.succ_mul]
    unfold Layout.stride;omega

theorem spread_code (l : Layout) (p : P) :
    atZ (spread l p) l.B=atZ p (Full77.Pack.unit (l.block*l.stride)) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [spread,atZ,atZ,←ih,Layout.B,padcode,Layout.stride,Nat.mul_succ,Full77.Pack.unit_add]
    ring

theorem spread_mass (l : Layout) (p : P) (i : ℕ) : l.mass (spread l p) i=l.cost i*wt p := by
  induction p generalizing i with
  | nil => simp [spread,Layout.mass,wt]
  | cons a p ih =>
    have hd : l.cost (i+1+l.degree)=l.cost i := by
      rw [show i+1+l.degree=i+l.stride by unfold Layout.stride;omega,Layout.cost,Nat.add_mod_right]
      rfl
    rw [spread,Layout.mass,padmass,ih,hd,wt_cons];ring

noncomputable section
def row : P → ℂ → ℂ
  | [],_ => 0
  | c::p,t => c+t*row p t

theorem row_cast (p : P) (t : ℝ) : row p t=ev p t := by
  induction p with
  | nil => simp [row,ev]
  | cons c p ih => rw [row,ev,ih,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
theorem row_size (p : P) {t : ℂ} (ht : ‖t‖ ≤ 1) : ‖row p t‖ ≤ wt p := by
  induction p with
  | nil => simp [row,wt]
  | cons c p ih =>
    rw [row,wt_cons,Int.cast_add,←At.norm_int]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans ih

theorem spread_val {l : Layout} (t : At l) (p : P) (i : ℕ) :
    t.value (spread l p) i=t.mono i*row p t.v := by
  induction p generalizing i with
  | nil => simp [spread,At.value,row]
  | cons a p ih =>
    have hd : t.mono (i+1+l.degree)=t.mono i*t.v := by
      rw [show i+1+l.degree=i+l.stride by unfold Layout.stride;omega,At.mono,Nat.add_mod_right,
        Nat.add_div_right _ l.pos,pow_succ,At.mono]
      ring
    rw [spread,At.value,padval,ih,hd,row]
    ring
end

def wave (l : Layout) (p : P) (i : ℕ) : Grid l :=
  if i < l.stride then
    ⟨(Full77.Packed.packShift 10 (l.block*l.stride) p) <<< (l.block*i), i+p.length*l.stride,
      l.cost i*wt p,0⟩
  else Grid.lit l 0 (wt p)

theorem wave_fits {l : Layout} (t : At l) (p : P) (i : ℕ) :
    Grid.Fits t (wave l p i) (t.u^i*row p t.v/l.S) := by
  have hp : (l.S:ℂ) ≠ 0 := Int.cast_ne_zero.mpr l.sp.ne'
  unfold wave
  split_ifs with h
  · refine ⟨pad i (spread l p),?_,?_,?_,?_⟩
    · dsimp only
      rw [Full77.Packed.packShift_eq,Full77.Packed.balanced_eq,Int.shiftLeft_eq,←spread_code]
      unfold Layout.B
      rw [padcode,mul_comm]
      rfl
    · rw [padlen,spread_len]
    · rw [padmass,zero_add,spread_mass]
    · rw [padval,zero_add,spread_val,At.mono,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,pow_zero,
        mul_one,mul_div_cancel₀ _ hp,sub_self,norm_zero]
      simp
  · apply Grid.Fits.lit
    rw [Int.cast_zero,sub_zero,mul_div_cancel₀ _ hp,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) t.us)).trans (row_size p t.vs)

end Whole77.Bivariate
