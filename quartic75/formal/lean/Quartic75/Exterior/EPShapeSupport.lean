import Quartic75.Exterior.EPShapeTilt
import Quartic75.Exterior.EPEnergyDiff

/-! # Radial growth of the nominal peak deficit -/

namespace Peak75
noncomputable section
open Quartic75 Set Function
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
  have hz := z_support ((by norm_num : (0:ℝ)<75/1000).trans_le (Coords.Z_lower ht)) hu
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
end Peak75
