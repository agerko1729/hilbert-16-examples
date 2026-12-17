import Quartic77.Upper.Exterior.Packed

/-!
# Dyadic error calculus for polynomial proposals
-/
namespace Quartic77.Packed
set_option autoImplicit false
variable {g : Grid} {x y u v : ℝ} {a : Code g} {d n : ℕ} {p : Poly} {l r : ℤ}

noncomputable def dy (d : ℕ) : ℝ := 1/2^d

theorem dy_pos (d : ℕ) : 0 < dy d := by unfold dy; positivity
theorem dy_anti (h : d ≤ n) : dy n ≤ dy d :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
theorem dy_add (d n : ℕ) : dy (d+n) = dy d * dy n := by rw [dy,dy,dy,pow_add]; ring
theorem dy_le_one (d : ℕ) : dy d ≤ 1 := by simpa [dy] using dy_anti (Nat.zero_le d)
theorem dy_shift (d n : ℕ) : 2^n*dy (d+n)=dy d := by
  rw [dy_add,dy,dy]
  field_simp

def Code.bump (a : Code g) (d : ℕ) : Code g :=
  {a with err := a.err+2^(a.prec-d)}

theorem Fits.bump (h : Fits u v a x) (he : |x-y| ≤ dy d) : Fits u v (a.bump d) y := by
  obtain ⟨p,hp,hw,hh,hd,hx⟩ := h
  refine ⟨p,hp,hw,hh,hd,?_⟩
  change |2^a.prec*y-eval p u v| ≤ ((a.err+2^(a.prec-d):ℤ):ℝ)
  push_cast
  have hm : (2:ℝ)^a.prec*dy d ≤ 2^(a.prec-d) := by
    rw [dy,mul_one_div,div_le_iff₀ (by positivity),←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show 2^a.prec*y-eval p u v=(2^a.prec*x-eval p u v)+2^a.prec*(y-x) by ring]
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^a.prec),abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hm

def codeX (g : Grid) (n : ℕ) (a : MidChord.Poly.P) := exactP g n (a.map (fun j => [j]))
noncomputable def valX (n : ℕ) (a : MidChord.Poly.P) (u : ℝ) := MidChord.Poly.ev a u/2^n

theorem val_X (n : ℕ) (a : MidChord.Poly.P) (u v : ℝ) :
    val n (a.map (fun j => [j])) u v = valX n a u := by
  unfold val valX
  congr 1
  induction a with
  | nil => rfl
  | cons c p ih => simp only [List.map_cons,eval,MidChord.Poly.ev,mul_zero,add_zero,ih]

theorem Fits.codeX (g : Grid) (n : ℕ) (a : MidChord.Poly.P) (u v : ℝ) :
    Fits u v (codeX g n a) (valX n a u) := by
  rw [←val_X n a u v]
  exact Fits.exactP _ _ _ _ _

def Code.half (a : Code g) : Code g := { a with prec := a.prec+1 }

theorem Fits.half (h : Fits u v a x) : Fits u v a.half (x/2) := by
  obtain ⟨p,hp,hw,hh,hd,hx⟩ := h
  refine ⟨p,hp,hw,hh,hd,?_⟩
  change |2^(a.prec+1)*(x/2)-eval p u v| ≤ a.err
  rw [pow_succ,show 2^a.prec*2*(x/2)=2^a.prec*x by ring]
  exact hx

def atom (g : Grid) (n : ℕ) (z : ℤ) := constant g n z 0
noncomputable def real (n : ℕ) (z : ℤ) : ℝ := z/2^n

theorem Fits.atom (g : Grid) (n : ℕ) (z : ℤ) (u v : ℝ) :
    Fits u v (atom g n z) (real n z) := by
  apply Fits.constant
  simp [real,mul_div_cancel₀]

def varV (g : Grid) := exactP g 0 [[0,1]]

theorem Fits.varV (g : Grid) (u v : ℝ) : Fits u v (varV g) v := by
  simpa [Packed.varV,val,eval,MidChord.Poly.ev] using Fits.exactP g 0 [[0,1]] u v

theorem Fits.sq (h : Fits u v a x) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (a*a) (x^2) := by rw [pow_two]; exact h.mul h hu hv

theorem Fits.slice (g : Grid) (n : ℕ) (p : Poly) (u v : ℝ) (s : ℤ) :
    Fits u v (Packed.exactP g n (Packed.slice p s)) (val n p u s) := by
  rw [← val_at n p u v s]; exact Fits.exactP _ _ _ _ _

end Quartic77.Packed
