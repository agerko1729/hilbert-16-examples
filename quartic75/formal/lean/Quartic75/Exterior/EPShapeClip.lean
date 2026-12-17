import Quartic75.Exterior.EPShapeSize
import Quartic75.Exterior.EPCoordsBound
import Quartic75.Center.CCShapeClip

/-! # Both peak coordinates stay on a common tile on the height band -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma kvmin : k vmin = 0 := by rw [k,vmin_sq,sub_self]

lemma k_nonneg (hv : vmin ≤ v) : 0 ≤ k v := by
  rw [k,←vmin_sq,sub_nonneg]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hv _) Coords.a_pos.le

lemma Z_upper (hv : vmin ≤ v) (u : ℝ) : Z v u ≤ 1 := by
  have h₁ := k_nonneg hv
  have h₂ := Coords.q_pos
  have h₃ : 0 ≤ 1-p/q := by linarith only [pq_bounds.1]
  unfold Z
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

lemma maxv (hv : |v| ≤ 7) : max vmin v ∈ Icc vmin 7 :=
  ⟨le_max_left _ _,max_le (by linarith only [vmin_bounds.2]) (le_of_abs_le hv)⟩

lemma logK {u : ℝ} (hv : v ∈ Icc vmin 7) (hu : |u| ≤ 5000) :
    Real.log (max (1/G^2) (K j b v u))/Chart.m ≤ 11/1000 := by
  have h₁ : 1/G^2 ≤ 1 := (div_le_one (pow_pos G_pos _)).mpr (one_le_pow₀ G_one)
  have h₂ : 1/(2*G) ≤ 1 := (div_le_one (by linarith only [G_pos])).mpr (by linarith only [G_one])
  have h₃ : K j b v u ≤ 151 := by
    have h := (abs_le.mp (Coords.perturbation (j:=j) (b:=b) hv hu)).1
    unfold K
    linarith only [h,h₂,Coords.k_upper hv]
  have hb := Real.log_le_log (lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos _)) (le_max_left _ _))
    (show max (1/G^2) (K j b v u) ≤ 2^8 from max_le (by linarith only [h₁]) (by linarith only [h₃]))
  rw [Real.log_pow,Nat.cast_ofNat] at hb
  rw [div_le_iff₀ Chart.m_pos]
  linarith only [hb,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Chart.m_bounds.1]

lemma logZ (hv : vmin ≤ v) (u : ℝ) : Real.log (max (1/1000) (Z v u)) ≤ 0 :=
  Real.log_nonpos (by positivity) (max_le (by norm_num) (Z_upper hv u))

lemma B_floor {u : ℝ} (hv : |v| ≤ 7) (hu : |u| ≤ 5000) : -(12/100) ≤ B j b v u := by
  have h₁ := logK (j:=j) (b:=b) (maxv hv) hu
  have h₂ := logZ (maxv hv).1 u
  have h₃ := le_of_abs_le (Coords.regular (j:=j) (b:=b) (maxv hv) hu)
  unfold B
  linarith only [F0_bounds.1,h₁,h₂,h₃]

lemma logZ_floor {z : ℝ} (hh : -(112/1000)-hi j ≤ Real.log (max (1/1000) z)) :
    zmin j + 5/1000 ≤ z := by
  have hz : 0 < max (1/1000:ℝ) z := by positivity
  have h : zmin j + 5/1000 ≤ max (1/1000) z := by
    cases j
    · change -(112/1000)-22/10 ≤ _ at hh
      change 75/1000+5/1000 ≤ _
      have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<(8/100)^2)
        (by norm_num : (8/100:ℝ)^2 ≤ (2^7)⁻¹)
      rw [Real.log_pow,Real.log_inv,Real.log_pow] at h₁
      simp only [Nat.cast_ofNat] at h₁
      have h₂ := Real.log_two_gt_d9
      norm_num at h₂
      have h₃ : Real.log (8/100:ℝ) ≤ Real.log (max (1/1000) z) := by linarith only [h₁,h₂,hh]
      linarith only [(Real.log_le_log_iff (by norm_num) hz).mp h₃]
    · change -(112/1000)-1/1000 ≤ _ at hh
      change 875/1000+5/1000 ≤ _
      linarith only [hh,Real.log_le_sub_one_of_pos hz]
  have ht : 1/1000 < zmin j+5/1000 := by cases j <;> norm_num [zmin]
  exact (le_max_iff.mp h).resolve_left ht.not_ge

lemma margin {u : ℝ} (hv : |v| ≤ 7) (hu : |u| ≤ 5000)
    (hb : B j b v u ≤ hi j+1/10^6) :
    vmin < v ∧ 99/G ≤ k v ∧ zmin j+5/1000 ≤ Z v u := by
  let t := max vmin v
  have ht : t ∈ Icc vmin 7 := maxv hv
  have hreg := le_of_abs_le (Coords.regular (j:=j) (b:=b) ht hu)
  have hf : -(101/1000)-hi j ≤ Real.log (max (1/1000) (Z t u)) +
      Real.log (max (1/G^2) (K j b t u))/Chart.m := by
    change F0 - Real.log (max (1/1000) (Z t u)) -
      Real.log (max (1/G^2) (K j b t u))/Chart.m -
      ep b*Real.log (max (1/10^6) (Jlog j b t u)) ≤ _ at hb
    linarith only [hb,hreg,F0_bounds.1]
  have hK : 99/G ≤ k t := by
    apply Center75.Shape.unclip_K (s:= -(ep b*Aux.shift u (W j t u))) (Z_upper ht.1 u)
    · rw [abs_neg]; exact Coords.perturbation ht hu
    · have hh : hi j ≤ 3 := by cases j <;> norm_num [hi]
      rw [← sub_eq_add_neg]
      exact le_trans (by linarith only [hh]) hf
  have hZ : zmin j + 5/1000 ≤ Z t u := logZ_floor
    (by linarith only [hf,logK (j:=j) (b:=b) ht hu])
  have hv' : vmin < v := by
    by_contra! hn
    rw [show t=vmin from max_eq_left hn,kvmin] at hK
    exact (div_pos (by norm_num) G_pos).not_ge hK
  rw [show t=v from max_eq_right hv'.le] at hK hZ
  exact ⟨hv',hK,hZ⟩

lemma A_margin (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    vmin < V s r ∧ 99/G ≤ k (V s r) ∧ zmin j+5/1000 ≤ Z (V s r) (X j b s r) := by
  apply margin (b:=b) (vy s hr).1 (X_size j b s hr)
  unfold A at ha
  linarith only [ha,depthN_pos j (Y s r),(abs_le.mp (depth_error j b (vy s hr).2)).1]

lemma Z_error {u u' : ℝ} (h : |u| ≤ 5000) (h' : |u'| ≤ 5000) (hc : |u-u'| ≤ 1/10^10) :
    |Z v u-Z v u'| ≤ 1/1000 := by
  have he : Z v u-Z v u' = -(1-p/q)*(u+u')*(u-u') := by unfold Z; ring
  have h₁ : |1-p/q| ≤ 1 := abs_le.mpr ⟨by linarith only [pq_bounds.1],pq_bounds.2.le⟩
  have h₂ : |u+u'| ≤ 10000 := (abs_add_le _ _).trans (by linarith only [h,h'])
  rw [he,abs_mul,abs_mul,abs_neg]
  calc
    _ ≤ (1:ℝ)*10000*(1/10^10) := by gcongr
    _ ≤ _ := by norm_num

end Shape

variable {j b : Bool} {s r : ℝ}

theorem A_tile' (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) (b' : Bool) :
    tile j (V s r) (X j b' s r) := by
  obtain ⟨hv,hk,hz⟩ := Shape.A_margin hr ha
  have hu : |X j b s r-X j b' s r| ≤ 1/10^10 := by
    have h := abs_sub_le (X j b s r) (X j false s r) (X j b' s r)
    rw [abs_sub_comm (X j false s r)] at h
    linarith only [h,Shape.X_error j b s hr,Shape.X_error j b' s hr]
  have hw := le_of_abs_le (Shape.Z_error (v:=V s r) (Shape.X_size j b s hr) (Shape.X_size j b' s hr) hu)
  exact ⟨hv,le_trans (div_le_div_of_nonneg_right (by norm_num) G_pos.le) hk,by linarith only [hz,hw]⟩

theorem A_tile (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) : tile j (V s r) (X j b s r) :=
  A_tile' hr ha b

end
end Peak75
