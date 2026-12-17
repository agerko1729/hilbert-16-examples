import Quartic77.Exterior.PeakTile
import Quartic77.Exterior.PeakCtrl

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EPEnergyBase, EPEnergyLog, EPEnergyOpen, EPEnergyDiff, EPEnergyLogCtrl, EPEnergyRaw, EPEnergy. -/

/-! # Removing the clips in a neighborhood of a peak-chart point -/
namespace Peak77.Energy
noncomputable section
open Quartic77.Fixed Filter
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

end
end Peak77.Energy

/-! # A logarithm and its partial derivatives away from zero -/
namespace Peak77.Energy
noncomputable section
open Function Filter
open scoped Topology
set_option autoImplicit false
variable {x y d : ℝ}

theorem log_size (hx : 1/(2*G) ≤ x) (hu : |x| ≤ G^3) : |Real.log x| ≤ G^3 := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hp := (one_div_pos.mpr hG).trans_le hx
  have hi : x⁻¹ ≤ 2*G := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ hG).mp hx]
  have hv : 2*G ≤ G^3 := by
    simpa only [pow_one] using (G_step (show 2 ≤ G by linarith only [G_ten]) 1).trans
      (G_mono (n:=3) (by decide))
  have hn := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hn
  rw [abs_le]
  constructor
  · linarith only [hn,hi,hv]
  · linarith only [Real.log_le_sub_one_of_pos hp,(le_abs_self x).trans hu]

private theorem log_gap (hx : 1/(2*G) ≤ x) (hy : 1/(2*G) ≤ y) :
    Real.log x-Real.log y ≤ 2*G*|x-y| := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hp := (one_div_pos.mpr hG).trans_le hx
  have hq := (one_div_pos.mpr hG).trans_le hy
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [show x/y-1 = (x-y)/y by field_simp,div_le_iff₀ hq]
  linarith only [le_abs_self (x-y),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hG).mp hy) (abs_nonneg (x-y))]

theorem log_lip (hx : 1/(2*G) ≤ x) (hy : 1/(2*G) ≤ y)
    (hd : 0 ≤ d) (h : |x-y| ≤ G^3*d) :
    |Real.log x-Real.log y| ≤ G^5*d := by
  have h' := log_gap hy hx
  rw [abs_sub_comm] at h'
  have hb : 2*G*|x-y| ≤ G^5*d := calc
    _ ≤ 2*G*(G^3*d) := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) G_pos.le)
    _ = (2*G^4)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (G_step (by linarith only [G_ten]) 4) hd
  exact abs_le.mpr ⟨by linarith only [h',hb],(log_gap hx hy).trans hb⟩

theorem inv_cost : 4*(2*G+1)^3*(G^3+1)^2 ≤ G^10 := by
  have h := G_pos
  have hu : 1 ≤ G^3 := one_le_pow₀ G_one
  calc
    _ ≤ 4*(3*G)^3*(2*G^3)^2 := by gcongr <;> linarith only [G_ten,hu]
    _ = 432*G^9 := by ring
    _ ≤ _ := G_step (le_trans (by norm_num) (G_ge 3 (by decide))) 9

theorem log_cost : 4*G^3*G^10 ≤ G^14 := by
  rw [show 4*G^3*G^10 = 4*G^13 by ring]
  exact G_step (by linarith only [G_ten]) 13

variable {f : ℝ → ℝ → ℝ}

theorem log_first (h : ContDiffAt ℝ 2 (uncurry f) (x,y)) (hu : f x y ≠ 0) :
    uncurry (fun x y => d1 f x y * (f x y)⁻¹) =ᶠ[𝓝 (x,y)]
      uncurry (d1 (fun x y => Real.log (f x y))) := by
  filter_upwards [h.eventually (by simp),h.continuousAt.eventually_ne hu] with z hz hn
  exact ((d1_has (hz.differentiableAt (by norm_num))).log hn).deriv.symm

theorem log_second (h : ContDiffAt ℝ 2 (uncurry f) (x,y)) (hu : f x y ≠ 0) :
    uncurry (fun x y => d2 f x y * (f x y)⁻¹) =ᶠ[𝓝 (x,y)]
      uncurry (d2 (fun x y => Real.log (f x y))) := by
  filter_upwards [h.eventually (by simp),h.continuousAt.eventually_ne hu] with z hz hn
  exact ((d2_has (hz.differentiableAt (by norm_num))).log hn).deriv.symm

end
end Peak77.Energy

/-! # Regularity for the exterior charts where the clips are inactive -/
namespace Peak77.Energy
noncomputable section
open Quartic77.Fixed Function Filter
open scoped Topology
set_option autoImplicit false
variable {j b : Bool} {v u : ℝ}

theorem continuous (j b : Bool) : Continuous (uncurry (B j b)) :=
  continuous_aux j b fun _ h => w0_pos h

theorem w_smooth (h : 1/1000 < wSq v u) : ContDiffAt ℝ 2 (uncurry w) (v,u) := by
  have hd : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => wSq x.1 x.2) (v,u) := by
    unfold wSq k
    fun_prop
  have hw : wSq v u ≠ 0 := by linarith only [h]
  apply (hd.sqrt hw).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with x hx
  change Real.sqrt (max (1/1000) (wSq x.1 x.2)) = Real.sqrt (wSq x.1 x.2)
  rw [max_eq_right hx.le]

theorem J_smooth (hv : vmin ≤ v) (hw : 1/1000 < wSq v u) :
    ContDiffAt ℝ 2 (uncurry (Jlog j b)) (v,u) := by
  have hd : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w x.1 x.2) (v,u) := w_smooth hw
  change ContDiffAt ℝ 2 (fun x : ℝ × ℝ => Jlog j b x.1 x.2) (v,u)
  cases j
  · have hn : w v u + w0 v ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (w0_pos hv))
    have h0 : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w0 x.1) (v,u) := by unfold w0; fun_prop
    simp only [Jlog,Bool.false_eq_true,if_false,g]
    fun_prop (disch := assumption)
  · simp only [Jlog,if_true,wall,point,W]
    fun_prop

theorem smooth_aux (hv : vmin < v) (hw : 1/1000 < wSq v u)
    (hz : 1/1000 < Z v u) (hk : 1/G^2 < K j b v u) (hl : 1/10^6 < Jlog j b v u) :
    ContDiffAt ℝ 2 (uncurry (B j b)) (v,u) := by
  have hD : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => w x.1 x.2) (v,u) := w_smooth hw
  have hZ : ContDiffAt ℝ 2 (uncurry Z) (v,u) := by unfold uncurry Z k; fun_prop
  have hK : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => K j b x.1 x.2) (v,u) := by
    unfold K Aux.shift W k
    fun_prop
  have hJ := J_smooth (j:=j) (b:=b) hv.le hw
  have hz' : Z v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hz)
  have hk' : K j b v u ≠ 0 := ne_of_gt ((one_div_pos.mpr (pow_pos G_pos 2)).trans hk)
  have hj' : Jlog j b v u ≠ 0 := ne_of_gt (lt_trans (by norm_num) hl)
  have hh : ContDiffAt ℝ 2 (uncurry (raw j b)) (v,u) :=
    ((contDiffAt_const.sub (hZ.log hz')).sub (contDiffAt_const.mul (hK.log hk'))).sub
      (contDiffAt_const.mul (hJ.log hj'))
  exact hh.congr_of_eventuallyEq (unclip_aux hv hz hk hl hJ.continuousAt).symm

end
end Peak77.Energy

/-! # Regularity of the clipped deficit on the peak tiles -/
namespace Peak77.Energy
noncomputable section
open Function Filter
open scoped Topology
set_option autoImplicit false
variable {j b : Bool} {v u : ℝ}

theorem smooth (h : tile j v u) : ContDiffAt ℝ 2 (uncurry (B j b)) (v,u) := by
  obtain ⟨hq,hk,hl⟩ := Coords.inside (b:=b) h
  exact smooth_aux h.1 (lt_of_lt_of_le (by norm_num) (Coords.wSq_lower h)) hq hk hl

theorem unclip (h : tile j v u) :
    uncurry (raw j b) =ᶠ[𝓝 (v,u)] uncurry (B j b) := by
  obtain ⟨hq,hk,hl⟩ := Coords.inside (b:=b) h
  exact unclip_aux h.1 hq hk hl
    (J_smooth h.1.le (lt_of_lt_of_le (by norm_num) (Coords.wSq_lower h))).continuousAt

end
end Peak77.Energy

/-! # Uniform control of the logarithm and its first two derivatives -/
namespace Peak77.Energy
noncomputable section
set_option autoImplicit false
variable {j : Bool} {f : FN}

def logf (f : FN) (b : Bool) (x y : ℝ) := Real.log (f b x y)

theorem log_val (h : Val j f (G^3)) (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) :
    Val j (logf f) (G^14) := by
  apply Val.mono (C:=G^5) _ (G_mono (by decide))
  refine ⟨pow_nonneg G_pos.le _,?_,?_⟩
  · intro b x y ht
    exact (log_size (hp b x y ht) (h.size b x y ht)).trans (G_mono (by decide))
  · intro b c x y u v ht hu
    exact log_lip (hp b x y ht) (hp c u v hu) (by have := tiny_pos; positivity)
      (h.lip b c x y u v ht hu)

theorem log_ctrl
    (hs : ∀ b x y, tile j x y → ContDiffAt ℝ 2 (Function.uncurry (f b)) (x,y))
    (h : Ctrl j f (G^3)) (h1 : Ctrl j (fun b => d1 (f b)) (G^3))
    (h2 : Ctrl j (fun b => d2 (f b)) (G^3))
    (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) :
    (∀ b x y, tile j x y → ContDiffAt ℝ 2 (Function.uncurry (logf f b)) (x,y)) ∧
    Ctrl j (logf f) (G^14) ∧
    Ctrl j (fun b => d1 (logf f b)) (G^14) ∧
    Ctrl j (fun b => d2 (logf f b)) (G^14) := by
  have hG : 0 < 2*G := mul_pos (by norm_num) G_pos
  have hN (b x y) (ht : tile j x y) : f b x y ≠ 0 :=
    ((one_div_pos.mpr hG).trans_le (hp b x y ht)).ne'
  have hl (b x y) (ht : tile j x y) : ContDiffAt ℝ 2 (Function.uncurry (logf f b)) (x,y) :=
    (hs b x y ht).log (hN b x y ht)
  have hh := (h.inv hG hp).mono inv_cost
  have hF : Ctrl j (fun b => d1 (logf f b)) (G^14) :=
    ((h1.mul hh).mono log_cost).congr fun b x y ht => log_first (hs b x y ht) (hN b x y ht)
  have hS : Ctrl j (fun b => d2 (logf f b)) (G^14) :=
    ((h2.mul hh).mono log_cost).congr fun b x y ht => log_second (hs b x y ht) (hN b x y ht)
  exact ⟨hl,⟨fun b x y ht => (hl b x y ht).of_le (by norm_num),
    log_val h.val hp,hF.val,hS.val⟩,hF,hS⟩

end
end Peak77.Energy

/-! # Control of the peak deficit from that of its log arguments -/
namespace Peak77.Energy
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
variable {j : Bool}

theorem cLog {f : FN} (h : Ctrl2 j f (G^3))
    (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) : Ctrl2 j (logf f) (G^14) := by
  obtain ⟨hu,hv,hx,hy⟩ := log_ctrl h.smooth h.ctrl0 h.ctrl1 h.ctrl2 hp
  exact ⟨hu,hv,hx,hy⟩

theorem energy_ctrl (hZ : Ctrl2 j (fun _ => Z) (G^3)) (hK : Ctrl2 j (K j) (G^3))
    (hJ : Ctrl2 j (Jlog j) (G^3)) : Ctrl2 j (B j) (G^20) := by
  have hsm : 1/(2*G) ≤ (1:ℝ)/10^5 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [G_ge 5 (by decide)])
  have hz := cLog hZ fun b _ _ ht =>
    (hsm.trans (show (1:ℝ)/10^5 ≤ 1/100 by norm_num)).trans (Coords.range (b:=b) ht).1
  have hk := cLog hK fun _ _ _ ht => Coords.K_lower ht
  have hj := cLog hJ fun _ _ _ ht => hsm.trans (Coords.J_lower ht)
  have hf := Ctrl2.const (j:=j) amt
  have hm : |Chart.m⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr Chart.m_pos)]
    exact inv_le_one_of_one_le₀ (by linarith only [Chart.m_bounds.1])
  have hn := Ctrl2.const (j:=j) hm
  have he := (Ctrl2.ep (j:=j)).mono (show tiny ≤ 1 by linarith only [tiny_small])
  have hw : 1+G^14+8*1*G^14+8*1*G^14 ≤ G^20 := calc
    _ ≤ 18*G^14 := by linarith only [one_le_pow₀ (n:=14) G_one]
    _ ≤ G^15 := G_step (le_trans (by norm_num) (G_ge 2 (by decide))) 14
    _ ≤ _ := G_mono (by decide)
  have h : Ctrl2 j (raw j) (G^20) := (((hf.sub hz).sub (hn.mul hk)).sub (he.mul hj)).mono hw
  exact h.congr fun _ _ _ ht => unclip ht

end
end Peak77.Energy

/-! # The full exterior peak deficit has two controlled derivatives -/
namespace Peak77.Energy
noncomputable section
set_option autoImplicit false

theorem all (j : Bool) : Ctrl2 j (B j) (G^20) := by
  have h : G ≤ G^3 := by simpa only [pow_one] using G_mono (m:=1) (n:=3) (by decide)
  exact energy_ctrl ((Coords.Z_ctrl j).mono h) ((Coords.K_ctrl j).mono h)
    ((Coords.J_ctrl j).mono h)

theorem ctrlB (j : Bool) : Ctrl j (B j) (G^20) := (all j).ctrl0
theorem ctrl0 (j : Bool) : Val j (B j) (G^20) := (ctrlB j).val
theorem ctrl1 (j : Bool) : Ctrl j (fun b => d1 (B j b)) (G^20) := (all j).ctrl1
theorem ctrl2 (j : Bool) : Ctrl j (fun b => d2 (B j b)) (G^20) := (all j).ctrl2

end
end Peak77.Energy
