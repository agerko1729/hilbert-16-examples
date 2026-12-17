import Quartic77.Full.FOApprox

/-!
# Exclusion between the twenty short whole-oval brackets

Use the product formula for the ordinary comparison polynomial.
Each factor is separated from zero either by the distance to the
nearest end of the mesh interval, or by the radius of its bracket.
-/
namespace Full77.Upper
open Set Quartic77.Tangency
open Rescale (weight)
set_option autoImplicit false
set_option maxRecDepth 65536

private def margin (i j : ℕ) : ℤ :=
  max 6 (max (50*(i:ℤ)-100*(j+1)) (100*(j+1)-50*(i+1)))

private def prod (i : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => prod i n * margin i n

private theorem check : ∀ i : Fin 43,
    (2:ℤ)*2100^20 + 20000*(50*((i.val:ℤ)+1))^20 < 19000000*10^10*prod i.val 20 := by
  decide +kernel

variable {x : ℝ} {i : ℕ}

private theorem mesh (h : x ∈ Icc (0:ℝ) 1) :
    ∃ i : Fin 43, 50*(i.val:ℝ) ≤ 2100*x ∧ 2100*x ≤ 50*((i.val:ℝ)+1) := by
  let n := ⌊42*x⌋₊
  have hl : (n:ℝ) ≤ 42*x := Nat.floor_le (by linarith only [h.1])
  have hr : 42*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : n < 43 := by exact_mod_cast (show (n:ℝ) < 43 by linarith only [hl,h.2])
  exact ⟨⟨n,hn⟩,by change 50*(n:ℝ) ≤ _; linarith only [hl],
    by change _ ≤ 50*((n:ℝ)+1); linarith only [hr]⟩

def outside (x : ℝ) : Prop := ∀ j : Fin 20,
  x ∉ Ioo (ordinaryWindow j).left (ordinaryWindow j).right

private theorem dist (hx : outside x) (j : Fin 20) :
    6 ≤ |2100*x - 100*((j.val:ℝ)+1)| := by
  by_contra! hn
  have ho := abs_lt.mp hn
  apply hx j
  simp only [mem_Ioo,Window.left,Window.right,Window.atUnit,ordinaryWindow]
  push_cast
  constructor <;> linarith only [ho.1,ho.2]

private theorem factors (hx : outside x) (hl : 50*(i:ℝ) ≤ 2100*x)
    (hr : 2100*x ≤ 50*((i:ℝ)+1)) {j : ℕ} (hj : j < 20) :
    (margin i j:ℝ) ≤ 2100*|x-((j:ℝ)+1)/21| := by
  have hh := dist hx ⟨j,hj⟩
  change 6 ≤ |2100*x - 100*((j:ℝ)+1)| at hh
  have he : 2100*|x-((j:ℝ)+1)/21| = |2100*x - 100*((j:ℝ)+1)| := by
    rw [show 2100*x - 100*((j:ℝ)+1) = 2100*(x-((j:ℝ)+1)/21) by ring,abs_mul]
    norm_num
  rw [he,margin]
  push_cast
  refine max_le hh (max_le ?_ ?_)
  · exact (sub_le_sub_right hl _).trans (le_abs_self _)
  · linarith only [hr,neg_le_abs (2100*x-100*((j:ℝ)+1))]

private theorem lower (hx : outside x) (hl : 50*(i:ℝ) ≤ 2100*x) (hr : 2100*x ≤ 50*((i:ℝ)+1))
    (n : ℕ) (hn : n ≤ 20) :
    (prod i n:ℝ) ≤ 2100^n * |∏ j ∈ Finset.range n, (x-((j:ℝ)+1)/21)| := by
  induction n with
  | zero => simp [prod]
  | succ n ih =>
    have h0 : 0 ≤ (margin i n:ℝ) := by
      exact_mod_cast (show 0 ≤ margin i n from le_trans (by norm_num) (le_max_left 6 _))
    have h := mul_le_mul (ih (by omega)) (factors hx hl hr (show n < 20 by omega)) h0
      (mul_nonneg (by positivity) (abs_nonneg _))
    rw [prod,Int.cast_mul,Finset.prod_range_succ,pow_succ,abs_mul]
    exact h.trans_eq (by ring)

theorem model_gap (hx : x ∈ Icc (0:ℝ) 1) (ho : outside x) :
    2/10^10 + (2/10^6)*x^20 < |ordinary weight x| := by
  obtain ⟨i,hl,hr⟩ := mesh hx
  have hh := lower ho hl hr 20 le_rfl
  have h : (2:ℝ)*2100^20 + 20000*(50*((i.val:ℝ)+1))^20 <
      19000000*10^10*(prod i.val 20:ℝ) := by exact_mod_cast check i
  have hu := pow_le_pow_left₀ (show 0 ≤ 2100*x by linarith only [hx.1]) hr 20
  rw [mul_pow] at hu
  have hw : (19000000:ℝ) ≤ weight := by norm_num [weight]
  rw [ordinary_product,abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) hw)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  linarith only [hh,h,hu]

theorem below_first (hx : x ∈ Icc (0:ℝ) (1/25)) :
    2/10^10 + (2/10^6)*x^20 < ordinary weight x := by
  have ho : outside x := fun i h => (ordinary_domain i).1.not_ge (h.1.le.trans hx.2)
  have he := model_gap ⟨hx.1,hx.2.trans (by norm_num)⟩ ho
  have hp : 0 ≤ ordinary weight x := by
    rw [ordinary_product]
    apply mul_nonneg (le_trans (by norm_num) Rescale.weight_lower)
    have hn : ∀ j ∈ Finset.range 20, 0 ≤ ((j:ℝ)+1)/21 - x := by
      intro j _
      linarith only [hx.2,Nat.cast_nonneg (α:=ℝ) j]
    have hh := Finset.prod_nonneg hn
    simpa only [show ∀ j : ℕ, ((j:ℝ)+1)/21 - x = -(x-((j:ℝ)+1)/21) by intro; ring,
      Finset.prod_neg,Finset.card_range,show (-1:ℝ)^20 = 1 by norm_num,one_mul] using hh
  rwa [abs_of_nonneg hp] at he

end Full77.Upper
