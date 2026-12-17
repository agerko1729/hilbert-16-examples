import Quartic75.Exterior.EPShapeSupport
import Quartic75.Exterior.EPShapeClip

/-! # The inner and outer radii bracket every height in the peak band -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma at_six (hv : vmin < V s 6) (hu : V s 6 ≤ 22/10) : Y s 6 ≤ -4 ∨ 6 ≤ Y s 6 := by
  by_contra! hy
  unfold V v0 at hv hu
  unfold Y at hy
  nlinarith only [hv,hu,hy.1,hy.2,vmin_bounds.1,Real.sin_sq_add_cos_sq s]

lemma deep (hy : y ≤ -4) : 4 ≤ depth false false y := by
  rw [depthN,max_eq_right (by linarith only [hy])]
  have h := pow_le_pow_left₀ (show 0 ≤ (4:ℝ) by norm_num) (show (4:ℝ) ≤ -y by linarith only [hy]) 3
  linarith only [h]

lemma broad (hv : vmin ≤ v) (hy : 6 ≤ y) : 1 < U false false v y := by
  change _ < (v-u0)*(z false y-1)
  rw [zN,max_eq_left (by linarith only [hy])]
  have h₁ := Coords.v_gap hv
  have h₂ : 200 ≤ y^3-1 := by
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 6 by norm_num) hy 3]
  linarith only [mul_le_mul h₁ h₂ (by norm_num) (by linarith only [h₁])]

lemma top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := by
  by_contra! ha
  have hr : 6 ∈ rr := by norm_num
  have ht := A_tile' hr ha false
  have hy := at_six ht.1 (Coords.v_upper ht)
  have hx := abs_le.mp (Coords.u_upper ht)
  cases j
  · rcases hy with hy|hy
    · have h := deep hy
      have hp := (abs_le.mp (depth_error false b (vy s hr).2)).1
      have hh := B_floor (j:=false) (b:=b) (vy s hr).1 (X_size false b s hr)
      change B false b (V s 6) (X false b s 6)+depth false b (Y s 6) ≤ 22/10 at ha
      linarith only [h,hp,hh,ha]
    · have hu := broad ht.1.le hy
      exact hu.not_ge hx.2
  · change -1 ≤ 1-Y s 6 ∧ 1-Y s 6 ≤ 1 at hx
    rcases hy with hy|hy <;> linarith only [hy,hx.1,hx.2]

local notation "r₀" => (1/10^6:ℝ)

lemma begin_v (s : ℝ) : 479999/10^6 ≤ V s r₀ ∧ V s r₀ ≤ 480001/10^6 := by
  have h := abs_le.mp (Real.abs_cos_le_one s)
  unfold V v0
  constructor <;> linarith only [h.1,h.2]

lemma begin_y (s : ℝ) : 999999/10^6 ≤ Y s r₀ ∧ Y s r₀ ≤ 1000001/10^6 := by
  have h := abs_le.mp (Real.abs_sin_le_one s)
  unfold Y
  constructor <;> linarith only [h.1,h.2]

lemma begin_X (j b : Bool) (s : ℝ) : |X j b s r₀| ≤ 1/1000 := by
  have hv := begin_v s
  have hy := begin_y s
  have h : |X j false s r₀| ≤ 1/10^4 := by
    cases j
    · change |(V s r₀-u0)*(z false (Y s r₀)-1)| ≤ _
      rw [abs_mul,zN,max_eq_left (by linarith only [hy.1])]
      have hu : |V s r₀-u0| ≤ 1 := abs_le.mpr ⟨by linarith only [hv.1,u0_bounds.2],
        by linarith only [hv.2,u0_bounds.1]⟩
      have hq : |(Y s r₀)^3-1| ≤ 1/10^4 := by
        rw [abs_le]
        have hl := pow_le_pow_left₀ (by norm_num) hy.1 3
        have hr := pow_le_pow_left₀ (by linarith only [hy.1]) hy.2 3
        constructor <;> linarith only [hl,hr]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hq
    · change |1-Y s r₀| ≤ _
      rw [abs_le]; constructor <;> linarith only [hy.1,hy.2]
  have he := X_error j b s (r:=r₀) (by norm_num)
  linarith only [h,he,abs_sub_abs_le_abs_sub (X j b s r₀) (X j false s r₀)]

lemma begin_k (s : ℝ) : |k (V s r₀)-k v0| ≤ 1/10^5 := by
  have hh := begin_v s
  have hv : |(V s r₀)^2-v0^2| ≤ 2/10^6 := by
    rw [abs_le,v0]
    constructor <;> nlinarith only [hh.1,hh.2]
  rw [show k (V s r₀)-k v0 = a*((V s r₀)^2-v0^2) by unfold k; ring,abs_mul,abs_of_pos Coords.a_pos]
  exact (mul_le_mul a_bounds.2.le hv (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma begin_Z {u : ℝ} (hk : k v-k v0 ≤ 1/10^5) (hu : |u| ≤ 1/1000) :
    Z v0 l + 3/10^4 ≤ Z v u := by
  have hh := abs_le.mp hu
  have hl : 35/10^5 ≤ l^2-u^2 := by nlinarith only [l_bounds.1,hh.1,hh.2]
  have hq : (k v-k v0)/q ≤ 1/10^5 := (div_le_iff₀ Coords.q_pos).mpr (by linarith only [q_bounds.1,hk])
  have he : Z v u - Z v0 l = (1-p/q)*(l^2-u^2) - (k v-k v0)/q := by unfold Z; ring
  linarith only [he,mul_le_mul pq_bounds.1.le hl (by norm_num) (by linarith only [pq_bounds.1]),hq]

lemma begin_tile (j b : Bool) (s : ℝ) : tile j (V s r₀) (X j b s r₀) := by
  have hk := abs_le.mp (begin_k s)
  have hz := begin_Z hk.2 (begin_X j b s)
  have hl : zmin j ≤ 9/10 := by cases j <;> norm_num [zmin]
  have hg := one_div_le_one_div_of_le (by positivity) (G_ge 3 (by decide))
  exact ⟨by linarith only [(begin_v s).1,vmin_bounds.2],by linarith only [hk.1,hg,kref_bounds.1],
    by linarith only [hz,hl,Zref_bounds.1]⟩

lemma start_B {u : ℝ} (ht : tile j v u) (hz : Z v0 l + 3/10^4 ≤ Z v u)
    (hk : k v0 - 1/10^5 ≤ k v) : B j b v u ≤ 0 := by
  have h₁ := Coords.v_range ht
  have h₂ : |u| ≤ 5000 := (Coords.u_upper ht).trans (by norm_num)
  have hh := Coords.perturbation (j:=j) (b:=b) h₁ h₂
  have he := (abs_le.mp (Coords.regular (j:=j) (b:=b) h₁ h₂)).1
  rw [max_eq_right (Coords.inside (b:=b) ht).2.2.le] at he
  have hdelta : k v0 - K j b v u ≤ 1/10^4 := by
    unfold K
    have hg : 1/(2*G) ≤ 1/10^5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [G_ge 5 (by decide)])
    linarith only [hk,le_of_abs_le hh,hg]
  have hp : 1/100 ≤ K j b v u := by linarith only [hdelta,kref_bounds.1]
  have hq : 0 < Z v u := by linarith only [Zref_bounds.1,hz]
  have hlogZ : Real.log (Z v0 l)-Real.log (Z v u) ≤ -(3/10^4) := by
    apply le_trans (log_log (by linarith only [Zref_bounds.1]) hq)
    rw [div_le_iff₀ hq]
    linarith only [hz,Z_upper ht.1.le u]
  have hlogK : Real.log (k v0)-Real.log (K j b v u) ≤ 1/100 := by
    apply le_trans (log_log (by linarith only [kref_bounds.1]) (by linarith only [hp]))
    rw [div_le_iff₀ (by linarith only [hp])]
    linarith only [hdelta,hp]
  have hK : (Real.log (k v0)-Real.log (K j b v u))/Chart.m ≤ 1/10^4 := by
    rw [div_le_iff₀ Chart.m_pos]
    linarith only [hlogK,Chart.m_bounds.1]
  rw [sub_div] at hK
  rw [Coords.B_eq ht,F0]
  linarith only [hK,hlogZ,he]

lemma bottom (j b : Bool) (s : ℝ) : A j b s r₀ < 3/10^6 := by
  have hk := abs_le.mp (begin_k s)
  have hb := start_B (b:=b) (begin_tile j b s) (begin_Z hk.2 (begin_X j b s)) (by linarith only [hk.1])
  have hd := le_of_abs_le (depth_error j b (vy s (r:=r₀) (by norm_num)).2)
  have hh : depth j false (Y s r₀) = 0 := by
    cases j
    · rw [depthN,max_eq_left (by linarith only [(begin_y s).1]),sub_self]
    · rfl
  unfold A
  linarith only [hb,hh,hd]

end Shape

end
end Peak75
