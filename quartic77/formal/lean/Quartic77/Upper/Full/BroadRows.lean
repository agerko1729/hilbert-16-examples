import Quartic77.Upper.Full.Spread

/-! Reading polynomial data at two dyadic radii. -/
namespace Whole77.Bivariate
open MidChord.Poly
open Full77.Level (Rows)
set_option autoImplicit false

def compact : P → P
  | [] => []
  | a::p =>
    let q := compact p
    if a=0 ∧ q=[] then [] else a::q

def bits (l : Layout) (k i : ℕ) := 2240+k*i-l.bits
def readOne (l : Layout) (k i : ℕ) (p : P) : Grid l :=
  let w := wave l (compact (Full77.Pack.rounded (bits l k i) p)) i
  {w with err:=w.err+p.length}
def read (l : Layout) (k : ℕ) : Rows → ℕ → Grid l
  | [],_ => 0
  | p::ps,i => readOne l k i p + read l k ps (i+1)

noncomputable section

def series : Rows → ℂ → ℂ → ℂ
  | [],_,_ => 0
  | p::ps,x,y => row p x/(Full77.Level.S:ℂ)+y*series ps x y
def scaled (k : ℕ) (z : ℂ) := z/(Full77.Pack.unit k:ℂ)

theorem series_cast (p : Rows) (u v : ℝ) : series p u v=Full77.Level.val p u v := by
  induction p with
  | nil => simp [series,Full77.Level.val,Full77.Level.eval]
  | cons a p ih =>
    rw [series,ih,row_cast,Full77.Level.val,Full77.Level.val,Full77.Level.eval]
    simp only [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring

theorem series_holo (p : Rows) (x : ℂ) : Differentiable ℂ (series p x) := by
  induction p with
  | nil => exact differentiable_const _
  | cons a p ih => exact (differentiable_const _).add (differentiable_id.mul ih)

theorem row_compact (p : P) (x : ℂ) : row (compact p) x=row p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [compact]
    split_ifs with h
    · rw [row,row,←ih,h.1,h.2,row,Int.cast_zero,mul_zero,add_zero]
    · rw [row,row,ih]

theorem digit_err (k : ℕ) (c : ℤ) :
    ‖(c:ℂ)/(Full77.Pack.unit k:ℂ) - Full77.Pack.digit k c‖ ≤ 1 := by
  let S := Full77.Pack.unit k
  have hp : 0 < S := Full77.Pack.unit_pos _
  have hn : (S:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
  have he : |c-Full77.Pack.digit k c*S| ≤ S :=
    (Full77.Pack.digit_error k c).trans (by change S/2≤S;omega)
  change ‖(c:ℂ)/S-Full77.Pack.digit k c‖ ≤ 1
  rw [show (c:ℂ)/S-Full77.Pack.digit k c=((c-Full77.Pack.digit k c*S:ℤ):ℂ)/S by
    rw [Int.cast_sub,Int.cast_mul,sub_div,mul_div_cancel_right₀ _ hn],
    norm_div,At.norm_int,At.norm_int,abs_of_pos hp,div_le_one (Int.cast_pos.mpr hp)]
  exact Int.cast_le.mpr he

theorem row_round (k : ℕ) (p : P) {t : ℂ} (ht : ‖t‖≤1) :
    ‖row p t/(Full77.Pack.unit k:ℂ)-row (Full77.Pack.rounded k p) t‖ ≤ p.length := by
  induction p with
  | nil => simp [row,Full77.Pack.rounded]
  | cons a p ih =>
    change ‖row (a::p) t/_-row (Full77.Pack.digit k a::Full77.Pack.rounded k p) t‖ ≤ _
    rw [row,row,List.length_cons,Nat.cast_add,Nat.cast_one,show
      ((a:ℂ)+t*row p t)/(Full77.Pack.unit k:ℂ)-(Full77.Pack.digit k a+t*row (Full77.Pack.rounded k p) t) =
      t*(row p t/(Full77.Pack.unit k:ℂ)-row (Full77.Pack.rounded k p) t)+((a:ℂ)/(Full77.Pack.unit k:ℂ)-Full77.Pack.digit k a) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ (digit_err k a))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans ih
theorem Grid.Fits.expand {l : Layout} {x y : ℂ} {a : At l} {m : Grid l} (h : Grid.Fits a m x)
    {e : ℤ} (hr : ‖(l.S:ℂ)*y-(l.S:ℂ)*x‖ ≤ e) : Grid.Fits a {m with err:=m.err+e} y := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,h.code,h.length,h.mass,?_⟩
  change _ ≤ ((m.err+e:ℤ):ℝ)
  rw [Int.cast_add,add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ((l.S:ℂ)*x) _).trans (add_le_add hr h.err)

variable {l : Layout} (a : At l) (k : ℕ) (h : l.bits ≤ 2240)
include h

theorem factor (i : ℕ) :
    (l.S:ℂ)*(scaled k a.u)^i/(Full77.Level.S:ℂ) = a.u^i/(Full77.Pack.unit (bits l k i):ℂ) := by
  have hg : l.S*Full77.Pack.unit (bits l k i)=Full77.Level.S*(Full77.Pack.unit k)^i := by
    unfold Layout.S Full77.Level.S Full77.Pack.unit
    rw [←pow_mul,←pow_add,←pow_add]
    congr 1
    unfold bits;omega
  have hv : ∀ j, (Full77.Pack.unit j:ℂ)≠0 := fun j => Int.cast_ne_zero.mpr (Full77.Pack.unit_pos j).ne'
  rw [scaled,div_pow]
  have hz : (Full77.Level.S:ℂ)≠0 := hv _
  field_simp [hz,hv]
  have hr : (l.S:ℂ)*Full77.Pack.unit (bits l k i)=(Full77.Level.S:ℂ)*(Full77.Pack.unit k:ℂ)^i := by
    exact_mod_cast hg
  linear_combination a.u^i*hr

theorem one_fits (p : P) (i : ℕ) :
    Grid.Fits a (readOne l k i p) ((scaled k a.u)^i*(row p a.v/(Full77.Level.S:ℂ))) := by
  unfold readOne
  apply (wave_fits a _ i).expand
  rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr l.sp.ne'),row_compact,Int.cast_natCast]
  have he : (l.S:ℂ)*((scaled k a.u)^i*(row p a.v/(Full77.Level.S:ℂ))) =
      a.u^i*(row p a.v/(Full77.Pack.unit (bits l k i):ℂ)) := by
    linear_combination row p a.v * factor a k h i
  rw [he,←mul_sub,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a.us)).trans (row_round _ _ a.vs)

theorem read_fits (p : Rows) (i : ℕ) :
    Grid.Fits a (read l k p i) ((scaled k a.u)^i*series p a.v (scaled k a.u)) := by
  induction p generalizing i with
  | nil =>
    rw [read,series,mul_zero]
    change Grid.Fits a (Grid.lit l (l.S*(0:ℕ)) 0) 0
    simpa only [Nat.cast_zero] using Grid.Fits.num (t:=a) 0
  | cons x p ih =>
    rw [read,series,mul_add,←mul_assoc ((scaled k a.u)^i) (scaled k a.u),←pow_succ]
    exact (one_fits a k h x i).add (ih _)
theorem read_input (p : Rows) : Grid.Fits a (read l k p 0) (series p a.v (scaled k a.u)) := by
  simpa only [pow_zero,one_mul] using read_fits a k h p 0

end
end Whole77.Bivariate
