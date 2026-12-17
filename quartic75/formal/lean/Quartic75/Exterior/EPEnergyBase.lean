import Quartic75.Exterior.EPData

/-! # Removing the clips in a neighborhood of a peak-chart point -/
namespace Peak75.Energy
noncomputable section
open Quartic75 Filter
open scoped Topology
set_option autoImplicit false
variable {j b : Bool} {v u : ℝ}

def raw (j b : Bool) (v u : ℝ) :=
  F0 - Real.log (Z v u) - Chart.m⁻¹ * Real.log (K j b v u) -
    ep b * Real.log (Jlog j b v u)

private theorem cl {D : ℝ} {f : ℝ × ℝ → ℝ} (hd : 0 < D) (hf : Continuous f) :
    Continuous (fun x => Real.log (max D (f x))) :=
  (continuous_const.max hf).log (fun _ => (hd.trans_le (le_max_left _ _)).ne')

theorem continuous_aux (j b : Bool) (hp : ∀ v, vmin ≤ v → 0 < w0 v) :
    Continuous (Function.uncurry (B j b)) := by
  let t := fun x : ℝ × ℝ => max vmin x.1
  have ht : Continuous t := continuous_const.max continuous_fst
  have hZ : Continuous (fun x : ℝ × ℝ => Z (t x) x.2) := by unfold Z k; fun_prop
  have hw : Continuous (fun x : ℝ × ℝ => w (t x) x.2) := by unfold w wSq k; fun_prop
  have hK : Continuous (fun x : ℝ × ℝ => K j b (t x) x.2) := by
    unfold K Aux.shift W k
    fun_prop
  have hJ : Continuous (fun x : ℝ × ℝ => Jlog j b (t x) x.2) := by
    cases j
    · have hw0 : Continuous (fun x => w0 (t x)) := by unfold w0; fun_prop
      have hn (x : ℝ × ℝ) : w (t x) x.2 + w0 (t x) ≠ 0 :=
        ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hp _ (le_max_left _ _)))
      have htop : Continuous (fun x => (c*p/q)*(x.2-(t x-u0))) := by fun_prop
      exact ((ht.sub continuous_const).mul (continuous_const.sub
        (htop.div (hw.add hw0) hn))).div_const _
    · simp only [Jlog,if_true,wall,point,W]
      fun_prop
  have h₁ := cl (by norm_num : (0:ℝ)<1/1000) hZ
  have h₂ := cl (one_div_pos.mpr (pow_pos G_pos 2)) hK
  have h₃ := cl (by norm_num : (0:ℝ)<1/10^6) hJ
  exact ((continuous_const.sub h₁).sub (h₂.div_const _)).sub (continuous_const.mul h₃)

theorem unclip_aux (hv : vmin < v) (hz : 1/1000 < Z v u)
    (hk : 1/G^2 < K j b v u) (hl : 1/10^6 < Jlog j b v u)
    (hj : ContinuousAt (Function.uncurry (Jlog j b)) (v,u)) :
    Function.uncurry (raw j b) =ᶠ[𝓝 (v,u)] Function.uncurry (B j b) := by
  have hZ : ContinuousAt (fun x : ℝ × ℝ => Z x.1 x.2) (v,u) := by unfold Z k; fun_prop
  have hK : ContinuousAt (fun x : ℝ × ℝ => K j b x.1 x.2) (v,u) := by
    unfold K Aux.shift W w wSq k
    fun_prop
  have hV : ContinuousAt (fun x : ℝ × ℝ => x.1) (v,u) := continuousAt_fst
  filter_upwards [hV.eventually (lt_mem_nhds hv),hZ.eventually (lt_mem_nhds hz),
    hK.eventually (lt_mem_nhds hk),hj.eventually (lt_mem_nhds hl)] with x h1 h2 h3 h4
  change raw j b x.1 x.2 = B j b x.1 x.2
  change _ < Jlog j b x.1 x.2 at h4
  simp only [B,raw,max_eq_right h1.le,max_eq_right h2.le,max_eq_right h3.le,max_eq_right h4.le]
  rw [div_eq_mul_inv,mul_comm (Real.log (K j b x.1 x.2))]

theorem grad_aux (hv : vmin < v) (hz : 1/1000 < Z v u) (hk : 1/G^2 < k v) :
    d1 (B j false) v u = 2*a*v/(q*Z v u) - 2*a*v/(Chart.m*k v) ∧
    d2 (B j false) v u = 2*(1-p/q)*u/Z v u := by
  let J := fun v u => F0-Real.log (Z v u)-Real.log (k v)/Chart.m
  have he : Function.uncurry (B j false) =ᶠ[𝓝 (v,u)] Function.uncurry J := by
    have hZ : ContinuousAt (fun x : ℝ × ℝ => Z x.1 x.2) (v,u) := by unfold Z k; fun_prop
    have hK : ContinuousAt (fun x : ℝ × ℝ => k x.1) (v,u) := by unfold k; fun_prop
    have hV : ContinuousAt (fun x : ℝ × ℝ => x.1) (v,u) := continuousAt_fst
    filter_upwards [hV.eventually (lt_mem_nhds hv),hZ.eventually (lt_mem_nhds hz),
      hK.eventually (lt_mem_nhds hk)] with x h1 h2 h3
    change B j false x.1 x.2 = J x.1 x.2
    simp only [B,J,K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero,max_eq_right h1.le,
      max_eq_right h2.le,max_eq_right h3.le]
  have hzk : Z v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hz)
  have hkk : k v ≠ 0 := ne_of_gt ((one_div_pos.mpr (pow_pos G_pos 2)).trans hk)
  have hK : HasDerivAt k (2*a*v) v := by
    apply ((((hasDerivAt_id' v).pow 2).const_mul a).sub_const k0).congr_deriv
    norm_num
    ring
  have h1 : HasDerivAt (fun t => Z t u) (-(2*a*v/q)) v :=
    (((hK.const_add 1).div_const q).const_sub 1).sub_const _
  have h2 : HasDerivAt (Z v) (-(2*(1-p/q)*u)) u := by
    apply ((((hasDerivAt_id' u).pow 2).const_mul (1-p/q)).const_sub (1-(1+k v)/q)).congr_deriv
    norm_num
    ring
  constructor
  · have e1 := he.comp_tendsto (show ContinuousAt (fun t => (t,u)) v by fun_prop)
    have hd := (((h1.log hzk).const_sub F0).sub ((hK.log hkk).div_const Chart.m))
    refine (hd.congr_of_eventuallyEq e1).deriv.trans ?_
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · have e2 := he.comp_tendsto (show ContinuousAt (fun t => (v,t)) u by fun_prop)
    have hd := ((h2.log hzk).const_sub F0).sub_const (Real.log (k v)/Chart.m)
    refine (hd.congr_of_eventuallyEq e2).deriv.trans ?_
    ring

theorem B_grad (h : tile j v u) :
    d1 (B j false) v u = 2*a*v/(q*Z v u) - 2*a*v/(Chart.m*k v) ∧
    d2 (B j false) v u = 2*(1-p/q)*u/Z v u := by
  apply grad_aux h.1
  · exact (show 1/1000 < zmin j by cases j <;> norm_num [zmin]).trans_le h.2.2
  · exact (one_div_lt_one_div_of_lt G_pos (by nlinarith only [G_ten])).trans_le h.2.1

#print axioms B_grad
end
end Peak75.Energy
