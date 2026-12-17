import Quartic77.Exterior.PeakBasis
import Quartic77.Exterior.PeakTile
import Quartic77.Flow.CCTile
import Quartic77.Exterior.PeakEnergy
import Quartic77.Flow.CCShapeClip
import Quartic77.Exterior.PeakCtrl

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPShapeSize, EPShapeTilt, EPShapeSupport, EPShapeClip, EPShapeEdge, EPShapeEst, EPShape, EPPolar, EPTheta. -/

/-! # Size and comparison of the chart coordinates -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma vy (s : ℝ) (hr : r ∈ rr) : |V s r| ≤ 7 ∧ |Y s r| ≤ 7 := by
  have hp : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/10^6).trans hr.1
  have h (x : ℝ) (hx : |x| ≤ 1) : |r*x| ≤ 6 := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp hx).trans hr.2
  have hv := h _ (Real.abs_cos_le_one s)
  have hy := h _ (Real.abs_sin_le_one s)
  unfold V Y v0
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<49574/100000)]
    linarith only [hv]
  · refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hy]

lemma vl (h : |v| ≤ 7) : |v-u0| ≤ 8 := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,u0_bounds.1,u0_bounds.2]

lemma pair_of {x y : ℝ} (hy : |y| ≤ 350) (he : |x-y| ≤ tiny) : PairBound tiny 400 x y :=
  ⟨by linarith only [abs_sub_abs_le_abs_sub x y,he,hy,tiny_small],by linarith only [hy],
    by linarith only [tiny_pos,he]⟩

lemma st {y : ℝ} (hy : |y| ≤ 7) : PairBound tiny 400 (stretch true y) (stretch false y) := by
  apply pair_of _ (Center77.stretch_close (hy.trans (by norm_num)))
  have h₁ : 0 ≤ max y 0 := le_max_right _ _
  have h₂ : max y 0 ≤ 7 := max_le (le_of_abs_le hy) (by norm_num)
  rw [stretch_nominal,abs_of_nonneg (pow_nonneg h₁ _)]
  exact (pow_le_pow_left₀ h₁ h₂ 3).trans (by norm_num)

lemma st' {y : ℝ} (hy : |y| ≤ 7) :
    PairBound tiny 400 (deriv (stretch true) y) (deriv (stretch false) y) := by
  apply pair_of _ (Center77.stretch_deriv_close (hy.trans (by norm_num)))
  have h₁ : 0 ≤ max y 0 := le_max_right _ _
  have h₂ : max y 0 ≤ 7 := max_le (le_of_abs_le hy) (by norm_num)
  rw [stretch_deriv_nominal,abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ h₁ h₂ 2]

lemma st_inv : PairBound tiny 10 (stretch true 1)⁻¹ (stretch false 1)⁻¹ := by
  have h (b : Bool) : |stretch b 1| ≤ 2 := by
    rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (Coords.stretch_one b).1)]
    exact (Coords.stretch_one b).2
  have h' : PairBound tiny 2 (stretch true 1) (stretch false 1) :=
    ⟨h _,h _,by linarith only [Center77.stretch_close (Y:=1) (by norm_num),tiny_pos]⟩
  exact (h'.inv tiny_pos.le (by norm_num) (Coords.stretch_one true).1
    (Coords.stretch_one false).1).mono tiny_pos.le (by norm_num)

lemma epair : PairBound tiny 1 (ep true) (ep false) := by
  have he := Center77.Geom.ep_tiny true
  change PairBound tiny 1 (ep true) 0
  exact ⟨le_trans he (by linarith only [tiny_small]),by norm_num,by simpa only [sub_zero,one_mul] using he⟩

lemma uvpair (j : Bool) (hy : |y| ≤ 7) : PairBound tiny (10^4) (Uv j true y) (Uv j false y) := by
  cases j
  · simp only [Uv,Bool.false_eq_true,if_false,z,div_eq_mul_inv]
    exact (((st hy).mul st_inv).sub (Cap75.PairBound.equal tiny_pos.le
      (show |(1:ℝ)| ≤ 1 by norm_num))).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 10^4 by norm_num)

lemma uypair (j : Bool) (hv : |v| ≤ 7) (hy : |y| ≤ 7) :
    PairBound tiny (10^6) (Uy j true v y) (Uy j false v y) := by
  cases j
  · simp only [Uy,Bool.false_eq_true,if_false,div_eq_mul_inv]
    exact ((Cap75.PairBound.equal tiny_pos.le (vl hv)).mul ((st' hy).mul st_inv)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(-1:ℝ)| ≤ 10^6 by norm_num)

lemma upair (j : Bool) (hv : |v| ≤ 7) (hy : |y| ≤ 7) :
    PairBound tiny (10^6) (U j true v y) (U j false v y) := by
  cases j
  · exact ((Cap75.PairBound.equal tiny_pos.le (vl hv)).mul (uvpair false hy)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |1-y| ≤ 10^6 by
      rw [abs_le] at hy ⊢
      constructor <;> linarith only [hy.1,hy.2])

lemma dpair (j : Bool) (hy : |y| ≤ 7) :
    PairBound tiny 1000 (depth j true y) (depth j false y) := by
  cases j
  · have hc : |y^3| ≤ 350 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hy 3).trans (by norm_num)
    have h := epair.mul (Cap75.PairBound.equal tiny_pos.le hy)
    exact ((st hy).sub ((Cap75.PairBound.equal tiny_pos.le hc).add h)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 1000 by norm_num)

lemma dypair (j : Bool) (hy : |y| ≤ 7) :
    PairBound tiny 1000 (depthY j true y) (depthY j false y) := by
  cases j
  · have hc : |3*y^2| ≤ 150 := by
      rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hy 2]
    exact ((st' hy).sub ((Cap75.PairBound.equal tiny_pos.le hc).add epair)).mono tiny_pos.le (by norm_num)
  · exact Cap75.PairBound.equal tiny_pos.le (show |(0:ℝ)| ≤ 1000 by norm_num)

lemma Xpair (j : Bool) (s : ℝ) (hr : r ∈ rr) : PairBound tiny (10^6) (X j true s r) (X j false s r) :=
  upair j (vy s hr).1 (vy s hr).2

lemma Xrpair (j : Bool) (s : ℝ) (hr : r ∈ rr) :
    PairBound tiny (10^7) (Xr j true s r) (Xr j false s r) := by
  obtain ⟨hv,hy⟩ := vy s hr
  have h := (uvpair j hy).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_cos_le_one s))
  have g := (uypair j hv hy).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s))
  exact (h.add g).mono tiny_pos.le (by norm_num)

lemma zN (y : ℝ) : z false y = (max y 0)^3 := by norm_num [z,stretch_nominal]
lemma depthN (y : ℝ) : depth false false y = (max y 0)^3-y^3 := by simp [depth,stretch_nominal,ep]
lemma depthN_pos (j : Bool) (y : ℝ) : 0 ≤ depth j false y := by
  cases j
  · rw [depthN]
    rcases le_total 0 y with h | h
    · rw [max_eq_left h,sub_self]
    · rw [max_eq_right h,sub_nonneg]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) h]
  · exact le_rfl

lemma X_error (j b : Bool) (s : ℝ) (hr : r ∈ rr) : |X j b s r-X j false s r| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · linarith only [(Xpair j s hr).close,tiny_le 18 (by decide)]

lemma depth_error (j b : Bool) (hy : |y| ≤ 7) : |depth j b y-depth j false y| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · linarith only [(dpair j hy).close,tiny_le 15 (by decide)]

lemma X_size (j b : Bool) (s : ℝ) (hr : r ∈ rr) : |X j b s r| ≤ 5000 := by
  have hh : |X j false s r| ≤ 4000 := by
    have hy := (vy s hr).2
    cases j
    · change |(V s r-u0)*(z false (Y s r)-1)| ≤ _
      rw [zN,abs_mul]
      have ha : |(max (Y s r) 0)^3-1| ≤ 401 := by
        have hp := (st hy).right
        rw [stretch_nominal] at hp
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [hp])
      exact (mul_le_mul (vl (vy s hr).1) ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · change |1-Y s r| ≤ _
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith only [hy])
  linarith only [abs_sub_abs_le_abs_sub (X j b s r) (X j false s r),X_error j b s hr,hh]

end Shape

end
end Peak77

/-! # Tilt of the radial tangent in nominal peak coordinates -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma slopeN (y : ℝ) : deriv (stretch false) y/stretch false 1 = 3*(max y 0)^2 := by
  rw [stretch_deriv_nominal,stretch_nominal]
  norm_num

lemma v_lower (hv : vmin ≤ v) : (2/3)*l ≤ v-u0 := by
  linarith only [vmin_bounds.1,hv,u0_bounds.2,l_bounds.2]

lemma tilt_neg (hv : vmin ≤ v) (hy : y ≤ 1) :
    U false false v y ≤ 0 ∧ -l ≤ l*(z false y-1) - (y-1)*Uy false false v y := by
  have hl : 0 ≤ l := by linarith only [l_bounds.1]
  have ht : 0 ≤ v-u0 := by linarith only [hl,v_lower hv]
  have hz : 0 ≤ z false y := by rw [zN]; positivity
  have hu : z false y ≤ 1 := by
    rw [zN]
    exact pow_le_one₀ (le_max_right _ _) (max_le hy zero_le_one)
  have hd : 0 ≤ Uy false false v y := by
    change 0 ≤ (v-u0)*(deriv (stretch false) y/stretch false 1)
    rw [slopeN]
    positivity
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hu)
  · linarith only [mul_nonneg hl hz, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd]

lemma tilt_pos (hv : vmin ≤ v) (hy : 1 ≤ y) :
    0 ≤ U false false v y ∧ l*(z false y-1) - (y-1)*Uy false false v y ≤ l := by
  have hl : 0 ≤ l := by linarith only [l_bounds.1]
  have ht : 0 ≤ v-u0 := by linarith only [hl,v_lower hv]
  have hz : z false y = y^3 := by rw [zN,max_eq_left (zero_le_one.trans hy)]
  have hd : Uy false false v y = (v-u0)*(3*y^2) := by
    simp only [Uy,Bool.false_eq_true,if_false,slopeN,max_eq_left (zero_le_one.trans hy)]
  have h : y^3-2 ≤ 2*y^2*(y-1) := by
    have h₁ : 0 ≤ (y-4/3)^2*(y+2/3) := by positivity
    nlinarith only [h₁]
  constructor
  · change 0 ≤ (v-u0)*(z false y-1)
    rw [hz]
    exact mul_nonneg ht (sub_nonneg.mpr (one_le_pow₀ hy))
  · rw [hz,hd]
    have h₁ := mul_le_mul_of_nonneg_left h hl
    have h₂ := mul_le_mul_of_nonneg_right (v_lower hv)
      (show 0 ≤ 3*y^2*(y-1) from mul_nonneg (by positivity) (sub_nonneg.mpr hy))
    linarith only [h₁,h₂]

lemma tilt_eq (s r : ℝ) : X false false s r-r*Xr false false s r =
    l*(z false (Y s r)-1) - (Y s r-1)*Uy false false (V s r) (Y s r) := by
  simp only [X,U,Xr,Uv,Bool.false_eq_true,if_false,V,Y,l]
  ring

lemma tangentX (j : Bool) (hv : vmin ≤ V s r) :
    (X j false s r)^2 - l^2 ≤ 2*X j false s r*(r*Xr j false s r) := by
  cases j
  · have he := tilt_eq s r
    rcases le_total (Y s r) 1 with hy | hy
    · obtain ⟨h₁,h₂⟩ := tilt_neg hv hy
      change X false false s r ≤ 0 at h₁
      rw [←he] at h₂
      nlinarith only [mul_le_mul_of_nonpos_left h₂ h₁,sq_nonneg (X false false s r+l)]
    · obtain ⟨h₁,h₂⟩ := tilt_pos hv hy
      change 0 ≤ X false false s r at h₁
      rw [←he] at h₂
      nlinarith only [mul_le_mul_of_nonneg_left h₂ h₁,sq_nonneg (X false false s r-l)]
  · have he : r*Xr true false s r = X true false s r := by
      simp only [X,U,Y,Xr,Uv,Uy,if_true]
      ring
    rw [he]
    nlinarith only [sq_nonneg l,sq_nonneg (X true false s r)]

lemma tangentY (j : Bool) (y : ℝ) : depth j false y ≤ (y-1)*depthY j false y := by
  cases j
  · simp only [depthN,depthY,Bool.false_eq_true,if_false,stretch_deriv_nominal,ep]
    rcases le_total 0 y with hy|hy
    · rw [max_eq_left hy]; ring_nf; exact le_rfl
    · rw [max_eq_right hy]
      nlinarith only [sq_nonneg y,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hy]
  · simp [depth,depthY]

end Shape

end
end Peak77

/-! # Radial growth of the nominal peak deficit -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

variable {j b : Bool} {s r : ℝ}

theorem A_r_of_tile (ht : tile j (V s r) (X j b s r)) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*Real.cos s +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY j b (Y s r)*Real.sin s :=
  Polar.radial ((Energy.smooth ht).differentiableAt (by norm_num))

theorem A_s_of_tile (ht : tile j (V s r) (X j b s r)) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-r*Real.sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY j b (Y s r)*(r*Real.cos s) :=
  Polar.angular ((Energy.smooth ht).differentiableAt (by norm_num))

namespace Shape
variable {v u : ℝ}

lemma log_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log a-Real.log b ≤ (a-b)/b := by
  rw [←Real.log_div ha.ne' hb.ne',sub_div,div_self hb.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ha hb)

lemma kfactor (v : ℝ) : k v = a*(v-vmin)*(v+vmin) := by
  rw [k,← vmin_sq]
  ring

lemma vp : 0 < vmin := by linarith only [vmin_bounds.1]
lemma vref : vmin < v0 := by unfold v0; linarith only [vmin_bounds.2]

lemma log_k (hv : vmin < v) :
    Real.log (k v) = Real.log a + Real.log (v-vmin) + Real.log (v+vmin) := by
  have hl := sub_pos.mpr hv
  have hr := add_pos (vp.trans hv) vp
  have ha := Coords.a_pos
  rw [kfactor,Real.log_mul (mul_pos ha hl).ne' hr.ne',Real.log_mul ha.ne' hl.ne']

lemma k_support (hv : vmin < v) :
    Real.log (k v0)-Real.log (k v) ≤ 2*a*v*(v0-v)/(k v) := by
  have hl := sub_pos.mpr hv
  have hr := add_pos (vp.trans hv) vp
  have ha := Coords.a_pos
  rw [log_k vref,log_k hv]
  have h := log_log (sub_pos.mpr vref) hl
  have g := log_log (add_pos (vp.trans vref) vp) hr
  calc
    _ ≤ (v0-vmin-(v-vmin))/(v-vmin) + (v0+vmin-(v+vmin))/(v+vmin) := by linarith only [h,g]
    _ = _ := by rw [kfactor]; field_simp; ring

lemma z_support {du : ℝ} (hz : 0 < Z v u) (hu : u^2-l^2 ≤ 2*u*du) :
    Real.log (Z v0 l) - Real.log (Z v u) ≤
    (2*a*v*(v-v0)/q + 2*(1-p/q)*u*du)/Z v u := by
  apply le_trans (log_log (lt_trans (by norm_num) Zref_bounds.1) hz)
  apply div_le_div_of_nonneg_right _ hz.le
  have he : Z v0 l - Z v u = (a/q)*(v^2-v0^2)+(1-p/q)*(u^2-l^2) := by unfold Z k; ring
  rw [he]
  calc
    _ ≤ (a/q)*(2*v*(v-v0)) + (1-p/q)*(2*u*du) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (v-v0)])
        (div_pos Coords.a_pos Coords.q_pos).le)
        (mul_le_mul_of_nonneg_left hu (le_trans (by norm_num) pq_bounds.1.le))
    _ = _ := by ring

lemma B_support {du : ℝ} (ht : tile j v u) (hu : u^2-l^2 ≤ 2*u*du) :
    B j false v u ≤ d1 (B j false) v u*(v-v0) + d2 (B j false) v u*du := by
  obtain ⟨h₁,h₂⟩ := Energy.B_grad ht
  have hz := z_support ((by norm_num : (0:ℝ)<40/1000).trans_le (Coords.Z_lower ht)) hu
  have hk := div_le_div_of_nonneg_right (k_support ht.1) Chart.m_pos.le
  rw [h₁,h₂,Coords.B_nominal ht,F0]
  convert add_le_add hz hk using 1 <;> ring

theorem grow (ht : tile j (V s r) (X j false s r)) :
    A j false s r ≤ r*d2 (A j false) s r := by
  have h := B_support ht (tangentX j ht.1.le)
  have hd := tangentY j (Y s r)
  rw [A_r_of_tile ht]
  change B j false (V s r) (X j false s r) + depth j false (Y s r) ≤ _
  refine (add_le_add h hd).trans_eq ?_
  unfold V Y
  ring

end Shape

end
end Peak77

/-! # Both peak coordinates stay on a common tile on the height band -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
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
    Real.log (max (1/G^2) (K j b v u))/Chart.m ≤ 4/1000 := by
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

lemma logZ_floor {z : ℝ} (hh : -(117/1000)-hi j ≤ Real.log (max (1/1000) z)) :
    zmin j + 5/1000 ≤ z := by
  have hz : 0 < max (1/1000:ℝ) z := by positivity
  have h : zmin j + 5/1000 ≤ max (1/1000) z := by
    cases j
    · change -(117/1000)-293/100 ≤ _ at hh
      change 40/1000+5/1000 ≤ _
      have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<(45/1000)^7)
        (by norm_num : (45/1000:ℝ)^7 ≤ (2^31)⁻¹)
      rw [Real.log_pow,Real.log_inv,Real.log_pow] at h₁
      simp only [Nat.cast_ofNat] at h₁
      have h₂ := Real.log_two_gt_d9
      norm_num at h₂
      have h₃ : Real.log (45/1000:ℝ) ≤ Real.log (max (1/1000) z) := by linarith only [h₁,h₂,hh]
      linarith only [(Real.log_le_log_iff (by norm_num) hz).mp h₃]
    · change -(117/1000)-1/1000 ≤ _ at hh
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
  have hf : -(113/1000)-hi j ≤ Real.log (max (1/1000) (Z t u)) +
      Real.log (max (1/G^2) (K j b t u))/Chart.m := by
    change F0 - Real.log (max (1/1000) (Z t u)) -
      Real.log (max (1/G^2) (K j b t u))/Chart.m -
      ep b*Real.log (max (1/10^6) (Jlog j b t u)) ≤ _ at hb
    linarith only [hb,hreg,F0_bounds.1]
  have hK : 99/G ≤ k t := by
    apply Center77.Shape.unclip_K (s:= -(ep b*Aux.shift u (W j t u))) (Z_upper ht.1 u)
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
end Peak77

/-! # The inner and outer radii bracket every height in the peak band -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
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
      change B false b (V s 6) (X false b s 6)+depth false b (Y s 6) ≤ 293/100 at ha
      linarith only [h,hp,hh,ha]
    · have hu := broad ht.1.le hy
      exact hu.not_ge hx.2
  · change -1 ≤ 1-Y s 6 ∧ 1-Y s 6 ≤ 1 at hx
    rcases hy with hy|hy <;> linarith only [hy,hx.1,hx.2]

local notation "r₀" => (1/10^6:ℝ)

lemma begin_v (s : ℝ) : 495739/10^6 ≤ V s r₀ ∧ V s r₀ ≤ 495741/10^6 := by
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
    Z v0 l + 2/10^4 ≤ Z v u := by
  have hh := abs_le.mp hu
  have hl : 25/10^5 ≤ l^2-u^2 := by nlinarith only [l_bounds.1,hh.1,hh.2]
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

lemma start_B {u : ℝ} (ht : tile j v u) (hz : Z v0 l + 2/10^4 ≤ Z v u)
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
  have hp : 1/500 ≤ K j b v u := by linarith only [hdelta,kref_bounds.1]
  have hq : 0 < Z v u := by linarith only [Zref_bounds.1,hz]
  have hlogZ : Real.log (Z v0 l)-Real.log (Z v u) ≤ -(2/10^4) := by
    apply le_trans (log_log (by linarith only [Zref_bounds.1]) hq)
    rw [div_le_iff₀ hq]
    linarith only [hz,Z_upper ht.1.le u]
  have hlogK : Real.log (k v0)-Real.log (K j b v u) ≤ 1/10 := by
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
end Peak77

/-! # Transfer of radial growth to the desingularized peak charts -/

namespace Peak77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

structure Control : Prop where
  val : ∀ j, Val j (B j) (G^20)
  fst : ∀ j, Val j (fun b => d1 (B j b)) (G^20)
  snd : ∀ j, Val j (fun b => d2 (B j b)) (G^20)

lemma coord_pair {f : FN} (h : Val j f (G^20)) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    PairBound tiny (G^21) (f true (V s r) (X j true s r)) (f false (V s r) (X j false s r)) := by
  have hp := h.pair true false (A_tile' hr ha true) (A_tile' hr ha false)
  have he : tiny+|V s r-V s r|+|X j true s r-X j false s r| ≤ G*tiny := by
    rw [sub_self,abs_zero,add_zero]
    have hl := (Xpair j s hr).close
    have hu := mul_le_mul_of_nonneg_right (G_ge 7 (by decide)) tiny_pos.le
    linarith only [hl,hu,tiny_pos]
  refine ⟨hp.left.trans (G_mono (by decide)),hp.right.trans (G_mono (by decide)),hp.close.trans ?_⟩
  calc
    _ ≤ G^20*(G*tiny) := mul_le_mul_of_nonneg_left he (pow_nonneg G_pos.le _)
    _ = G^21*tiny := by ring

lemma absorption : 2*G^21*1 + 2*G^21*10^7 + 2*1000*1 ≤ G^25 := by
  have hl : 1 ≤ G^21 := one_le_pow₀ G_one
  have hi : 10^8*G^21 ≤ G^25 := (G_step (G_ge 8 (by decide)) 21).trans (G_mono (by decide))
  linarith only [hl,hi]

theorem Control.value (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r-A j false s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.val j) hr ha
  have h₂ := dpair j (vy s hr).2
  have he : G^21+1000 ≤ G^25 := by linarith only [absorption,pow_pos G_pos 21]
  exact ((h₁.add h₂).mono tiny_pos.le he).close

theorem Control.slope (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r-d2 (A j false) s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.fst j) hr ha
  have h₂ := coord_pair (h.snd j) hr ha
  have h₃ := dypair j (vy s hr).2
  have hc := Cap75.PairBound.equal tiny_pos.le (Real.abs_cos_le_one s)
  have hs := Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s)
  have hu := Xrpair j s hr
  rw [A_r_of_tile (A_tile' hr ha true),A_r_of_tile (A_tile' hr ha false)]
  exact ((((h₁.mul hc).add (h₂.mul hu)).add (h₃.mul hs)).mono tiny_pos.le absorption).close

lemma minute : G^25*tiny ≤ 1/10^8 := by
  have h := suppressed (m:=25) (n:=1) (by decide)
  rw [pow_one] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 8 (by decide)))

theorem Control.lower (h : Control) (hr : r ∈ rr) (ha : A j b s r ∈ Icc (3/10^6:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := by
  have g := grow (A_tile' hr ha.2 false)
  have hf : 2/10^6 ≤ A j false s r := by
    cases b
    · linarith only [ha.1]
    · linarith only [ha.1,le_of_abs_le (h.value hr ha.2),minute]
  have hq : 2/10^7 ≤ d2 (A j false) s r := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ r by linarith only [hr.1])
    linarith only [hh,hf,g,hr.2]
  cases b
  · linarith only [hq]
  · linarith only [hq,(abs_le.mp (h.slope hr ha.2)).1,minute]

theorem Control.est (h : Control) : Est where
  continuous j b := Polar.continuous (Energy.continuous j b)
  smooth ht := Polar.smooth (Energy.smooth ht)
  A_tile hr ha := Peak77.A_tile hr ha
  A_tile' hr ha b' := Peak77.A_tile' hr ha b'
  A_lower hr ha := h.lower hr ha
  A_close hr ha := h.value hr ha
  A_deriv_close hr ha := h.slope hr ha
  A_top := top
  A_bottom := bottom

end Shape

end
end Peak77

/-! # The peak angular charts on the regular band -/
namespace Peak77
noncomputable section
open Set
set_option autoImplicit false

theorem shape_control : Shape.Control where
  val := Energy.ctrl0
  fst j := (Energy.ctrl1 j).val
  snd j := (Energy.ctrl2 j).val

theorem shape_est : Shape.Est := shape_control.est

variable {j b : Bool} {s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

theorem A_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r - A j false s r| ≤ G^25*tiny := shape_est.A_close hr ha

theorem A_deriv_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny := shape_est.A_deriv_close hr ha

theorem A_lower (hr : r ∈ rr) (ha : A j b s r ∈ Icc (3/10^6:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := shape_est.A_lower hr ha

theorem A_bottom (j b : Bool) (s : ℝ) : A j b s (1/10^6) < 3/10^6 := shape_est.A_bottom j b s

theorem A_top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := shape_est.A_top j b s

end
end Peak77

/-! # The inverse radius on either negative-level component -/
namespace Peak77
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {j b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/10^6:ℝ) 6
local notation "H" => Ioo (4/10^6:ℝ) (hi j)

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  shape_est.A_smooth hr ha

theorem A_r (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*cos s +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY j b (Y s r)*sin s :=
  A_r_of_tile (shape_est.A_tile hr ha)

theorem A_s (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-r*sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY j b (Y s r)*(r*cos s) :=
  A_s_of_tile (shape_est.A_tile hr ha)

theorem R_mem (hh : h ∈ H) : R j b s h ∈ Ioo (1/10^6:ℝ) 6 :=
  shape_est.R_mem hh

theorem A_R (hh : h ∈ H) : A j b s (R j b s h) = h :=
  shape_est.A_R hh

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  shape_est.R_unique hh hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  shape_est.R_smooth hh

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s :=
  shape_est.R_along hh hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s :=
  shape_est.R_s hh

theorem R_h (hh : h ∈ H) : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h :=
  shape_est.R_h hh

theorem R_tile' (hh : h ∈ H) (b' : Bool) : tile j (V s (R j b s h)) (X j b' s (R j b s h)) :=
  shape_est.R_tile' hh b'

theorem R_tile (hh : h ∈ H) : tile j (V s (R j b s h)) (X j b s (R j b s h)) :=
  shape_est.R_tile hh

theorem R_lower (hh : h ∈ H) : 1/10^7 ≤ d2 (A j b) s (R j b s h) :=
  shape_est.R_lower hh

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) :=
  shape_est.R_A_smooth hh

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R j b s h - R j b s h'| ≤ 10^7 * |h-h'| :=
  shape_est.R_lip hh hh'

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^26*tiny :=
  shape_est.R_close hh hh' hd

local notation "ρ" => R j b s h
theorem R_A_r (hh : h ∈ H) :
    d2 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*cos s +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xr j b s ρ + depthY j b (Y s ρ)*sin s :=
  A_r_of_tile (R_tile hh)

theorem R_A_s (hh : h ∈ H) :
    d1 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*(-ρ*sin s) +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xs j b s ρ + depthY j b (Y s ρ)*(ρ*cos s) :=
  A_s_of_tile (R_tile hh)

end
end Peak77

namespace Peak77
noncomputable section
open Set Real

theorem H_false {j : Bool} {h : ℝ} (hh : h ∈ Ioo (4/10^6:ℝ) (hi j)) (s : ℝ) :
    H j false s h = -(rad j false s (R j false s h) * d1 (R j false) s h + ang j false s (R j false s h)) := by
  have hr := R_lower (j:=j) (b := false) (s := s) hh
  have hn : d2 (A j false) s (R j false s h) ≠ 0 := by linarith
  have hd := (R_s (j:=j) (b := false) (s := s) hh).deriv
  change d1 (R j false) s h = _ at hd
  rw [hd]
  unfold H Num Denom
  rw [show rate false = 0 from rfl,zero_mul,add_zero]
  field_simp
  ring

end
end Peak77
