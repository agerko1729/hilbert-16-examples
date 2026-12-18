import Quartic77.Upper.Exterior.WholeBase
import Mathlib.Algebra.Ring.GeomSum

/-!
# Matching the two branches of the axis height

For each ratio t in (0,1), the pair (t z,z) on one level B is given
by a ratio of geometric sums. This parametrization is continuous up
to both endpoints. The intermediate value theorem gives two points on
one level where the period density is the same multiple of B'.
-/
namespace Peak77.Whole
open Set
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {x y t : ℝ}

private def S (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range n, t^j
private def high (t : ℝ) := A*S 2789 t/S 2790 t
private def low (t : ℝ) := t*high t

private theorem S_pos (n : ℕ) (ht : 0 ≤ t) : 0 < S (n+1) t := by
  unfold S
  rw [geom_sum_succ]
  positivity

private theorem S_cont (n : ℕ) : Continuous (S n) := by unfold S; fun_prop

private theorem high_cont : ContinuousOn high (Icc 0 1) :=
  (continuous_const.mul (S_cont _)).continuousOn.div (S_cont _).continuousOn
    (fun _ ht => (S_pos 2789 ht.1).ne')

private theorem low_cont : ContinuousOn low (Icc 0 1) := continuousOn_id.mul high_cont

private theorem high_zero : high 0 = A := by simp [high,S]
private theorem low_zero : low 0 = 0 := by simp [low]
private theorem low_one : low 1 = C := by
  simp only [low,high,S,one_mul,one_geom_sum,Nat.cast_ofNat,C,mul_comm A]

private theorem high_pos (ht : 0 ≤ t) : 0 < high t :=
  div_pos (mul_pos Apos (S_pos 2788 ht)) (S_pos 2789 ht)

private theorem high_lt (ht : 0 < t) : high t < A := by
  apply (div_lt_iff₀ (S_pos 2789 ht.le)).mpr
  apply mul_lt_mul_of_pos_left _ Apos
  have hs : S 2790 t = t^2789+S 2789 t := geom_sum_succ'
  rw [hs]
  exact lt_add_of_pos_left _ (pow_pos ht _)

private theorem equal_level (ht : 0 ≤ t) : B (low t) = B (high t) := by
  have hs : S 2790 t = t^2789+S 2789 t := geom_sum_succ'
  have hs' : S 2790 t = t*S 2789 t+1 := geom_sum_succ
  have he : high t*S 2790 t = A*S 2789 t := div_mul_cancel₀ _ (S_pos 2789 ht).ne'
  have hk : t^2789*(A-t*high t) = A-high t := by
    apply mul_right_cancel₀ (S_pos 2789 ht).ne'
    linear_combination (1-t^2789*t)*he + (A*t^2789)*hs' - A*hs
  unfold B low
  rw [mul_pow,mul_right_comm,hk,mul_comm]

private theorem good (ht : t ∈ Ioo 0 1) :
    0 < low t ∧ low t < C ∧ C < high t ∧ high t < A := by
  have hp := high_pos ht.1.le
  have hl : 0 < low t := mul_pos ht.1 hp
  have hh := high_lt ht.1
  have h : low t < high t := by unfold low; linarith only [mul_lt_mul_of_pos_right ht.2 hp]
  obtain ⟨ha,hb⟩ := B_pair hl.le hh.le h (equal_level ht.1.le)
  exact ⟨hl,ha,hb,hh⟩

def coeff (x : ℝ) := E x*Real.sqrt (A-x)
def signal (x y : ℝ) := coeff x*y*(y-C) + coeff y*x*(C-x)
private def matching (t : ℝ) := signal (low t) (high t)

theorem coeff_cont : Continuous coeff := E_cont.mul (continuous_const.sub continuous_id).sqrt

private theorem matching_cont : ContinuousOn matching (Icc 0 1) :=
  (((coeff_cont.comp_continuousOn low_cont).mul high_cont).mul (high_cont.sub continuousOn_const)).add
    (((coeff_cont.comp_continuousOn high_cont).mul low_cont).mul (continuousOn_const.sub low_cont))

private theorem zero_pos : 0 < matching 0 := by
  rw [matching,high_zero,low_zero,signal,mul_zero,zero_mul,add_zero,coeff,sub_zero]
  exact mul_pos (mul_pos (mul_pos i0 (Real.sqrt_pos.mpr Apos)) Apos) (sub_pos.mpr CA)

private theorem below : ∃ t ∈ Ioo 0 1, matching t < 0 := by
  let x := C-1/10^9
  have hx : 0 < x ∧ x < C := by unfold x; constructor <;> linarith only [bounds.1]
  have hy : x ∈ Icc (low 0) (low 1) := by rw [low_zero,low_one]; exact ⟨hx.1.le,hx.2.le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num) low_cont hy
  have ho : t ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro eq; rw [←eq,low_zero] at he; exact hx.1.ne he
    · intro eq; rw [eq,low_one] at he; exact hx.2.ne' he
  obtain ⟨hp,hl,hr,hu⟩ := good ho
  have hv : E (low t) < 0 := by rw [he]; exact lt_of_le_of_lt (iNear le_rfl hx.2.le) (by norm_num)
  have hc : coeff (low t) < 0 :=
    mul_neg_of_neg_of_pos hv (Real.sqrt_pos.mpr (sub_pos.mpr (hl.trans CA)))
  have hd : coeff (high t) < 0 :=
    mul_neg_of_neg_of_pos (iRight hr.le hu.le) (Real.sqrt_pos.mpr (sub_pos.mpr hu))
  refine ⟨t,ho,?_⟩
  exact add_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc (Cpos.trans hr)) (sub_pos.mpr hr))
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hp) (sub_pos.mpr hl))

structure Pair where
  lo : ℝ
  hi : ℝ
  rate : ℝ
  pos : 0 < lo
  left : lo < C
  right : C < hi
  stop : hi < A
  eqn : B lo = B hi
  positive : 0 < rate
  match_lo : coeff lo = rate*lo*(C-lo)
  match_hi : coeff hi = rate*hi*(C-hi)

theorem pair_exists : Nonempty Pair := by
  obtain ⟨s,hs,hn⟩ := below
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hs.1.le
    (matching_cont.mono (Icc_subset_Icc le_rfl hs.2.le)) ⟨hn.le,zero_pos.le⟩
  have ht' : t ∈ Ioo 0 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2.trans_lt hs.2⟩
    intro he; rw [←he] at hz; exact zero_pos.ne' hz
  obtain ⟨hp,hl,hr,hu⟩ := good ht'
  let r := coeff (high t)/(high t*(C-high t))
  have hd : high t*(C-high t) < 0 := mul_neg_of_pos_of_neg (Cpos.trans hr) (sub_neg.mpr hr)
  have hc : coeff (high t) < 0 :=
    mul_neg_of_neg_of_pos (iRight hr.le hu.le) (Real.sqrt_pos.mpr (sub_pos.mpr hu))
  have hh : coeff (high t) = r*high t*(C-high t) := by
    rw [mul_assoc]; exact (div_mul_cancel₀ _ hd.ne).symm
  have he : coeff (low t) = r*low t*(C-low t) := by
    unfold matching signal at hz
    rw [hh] at hz
    apply mul_right_cancel₀ hd.ne
    linear_combination -hz
  exact ⟨⟨_,_,r,hp,hl,hr,hu,equal_level ht.1,div_pos_of_neg_of_neg hc hd,he,hh⟩⟩

end
end Peak77.Whole
