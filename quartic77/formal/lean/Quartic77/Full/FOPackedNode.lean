import Quartic77.Full.FOLevel
import Quartic77.Full.FOPackedModel

/-!
# Integer sample levels of packed bivariate proposals

Each row is a polynomial in the local arc coordinate. Packing it
once gives one integer coefficient in a polynomial in the level.
Horner evaluation and differentiation in the level can then operate
on these integers without unpacking the rows.
-/
namespace Full77.Packed
open MidChord.Poly
set_option autoImplicit false

def maxLen : Level.Rows → ℕ
  | [] => 0
  | r::p => max r.length (maxLen p)

def masses (p : Level.Rows) : P := p.map wt

def node (p : Level.Rows) (w : ℤ) : Model :=
  ⟨atZ (Level.atT p B) w,maxLen p,atZ (masses p) |w|,0⟩

def nodeDy (p : Level.Rows) (w : ℤ) : Model :=
  ⟨atZ (diff (Level.atT p B)) w,maxLen p.tail,atZ (diff (masses p)) |w|,0⟩

private def horner (w : ℤ) : Level.Rows → P
  | [] => []
  | r::p => plus r (scale w (horner w p))

private theorem eval_horner (p : Level.Rows) (w : ℤ) (t : ℝ) :
    ev (horner w p) t = Level.eval p t w := by
  induction p with
  | nil => rfl
  | cons r p ih => rw [horner,ev_plus,ev_scale,ih,Level.eval]

private theorem code_horner (p : Level.Rows) (w : ℤ) :
    atZ (horner w p) B = atZ (Level.atT p B) w := by
  have h := eval_horner p w B
  rw [Level.eval_at,atZ_ev,atZ_ev] at h
  exact_mod_cast h

private theorem length_horner (p : Level.Rows) (w : ℤ) :
    (horner w p).length = maxLen p := by
  induction p with
  | nil => rfl
  | cons r p ih => rw [horner,len_plus,len_scale,ih,maxLen]

private theorem mass_horner (p : Level.Rows) (w : ℤ) :
    wt (horner w p) ≤ atZ (masses p) |w| := by
  induction p with
  | nil => exact le_rfl
  | cons r p ih =>
    change wt (plus r (scale w (horner w p))) ≤ wt r + |w| * atZ (masses p) |w|
    refine (wt_plus _ _).trans ?_
    rw [wt_scale]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih (abs_nonneg w)) _

theorem node_fits (p : Level.Rows) (w : ℤ) (t : ℝ) :
    Model.Fits t (node p w) (Level.val p t w) := by
  refine ⟨horner w p,code_horner p w,(length_horner p w).le,mass_horner p w,?_⟩
  change |(Level.S:ℝ) * (Level.eval p t w / Level.S) - ev (horner w p) t| ≤ ((0:ℤ):ℝ)
  rw [mul_div_cancel₀ _ Level.Sp.ne',eval_horner,sub_self,abs_zero,Int.cast_zero]

private theorem scale_code (r : P) (n : ℤ) : atZ (scale n r) B = n * atZ r B := by
  have h := ev_scale n r (B:ℝ)
  rw [atZ_ev,atZ_ev] at h
  exact_mod_cast h

private theorem idx_code (p : Level.Rows) (n : ℤ) :
    Level.atT (Level.idx n p) B = idx n (Level.atT p B) := by
  induction p generalizing n with
  | nil => rfl
  | cons r p ih =>
    change (atZ (scale n r) B :: Level.atT (Level.idx (n+1) p) B) =
      (n*atZ r B :: idx (n+1) (Level.atT p B))
    rw [scale_code,ih]

private theorem idx_masses (p : Level.Rows) (n : ℤ) (hn : 0 ≤ n) :
    masses (Level.idx n p) = idx n (masses p) := by
  induction p generalizing n with
  | nil => rfl
  | cons r p ih =>
    change (wt (scale n r) :: masses (Level.idx (n+1) p)) = (n*wt r :: idx (n+1) (masses p))
    rw [wt_scale,abs_of_nonneg hn,ih _ (by omega)]

private theorem idx_maxLen (p : Level.Rows) (n : ℤ) :
    maxLen (Level.idx n p) = maxLen p := by
  induction p generalizing n with
  | nil => rfl
  | cons r p ih => rw [Level.idx,maxLen,maxLen,len_scale,ih]

theorem nodeDy_eq (p : Level.Rows) (w : ℤ) : nodeDy p w = node (Level.dy p) w := by
  unfold node nodeDy Level.dy diff
  rw [idx_code,idx_masses _ _ (by norm_num),idx_maxLen]
  cases p <;> rfl

theorem nodeDy_fits (p : Level.Rows) (w : ℤ) (t : ℝ) :
    Model.Fits t (nodeDy p w) (Level.val (Level.dy p) t w) := by
  rw [nodeDy_eq]
  exact node_fits _ _ _

#print axioms node_fits
#print axioms nodeDy_fits
end Full77.Packed
