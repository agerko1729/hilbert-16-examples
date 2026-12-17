import Quartic77.Exterior.AnnularTile
import Quartic77.Exterior.PeakEnergy
import Quartic77.Exterior.AnnularCtrl

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAEnergyBase, EAEnergyDiff, EAEnergyLogCtrl, EAEnergyRaw, EAEnergy. -/

/-! # The clipped deficit and its smooth local representative -/
namespace Annular77.Energy
open Quartic77.Fixed Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

variable {w u : ℝ} {j b : Bool}

def raw (j b : Bool) (w u : ℝ) :=
  -Real.log (Z j w u) - Chart.m⁻¹*Real.log (K j b w u) - ep b*Real.log (Jlog j w u)

theorem continuous_aux (j b : Bool) (ha : ∀ u, 0 < a j u) : Continuous (uncurry (B j b)) := by
  have h1 (s : ℝ) : 1+s^2 ≠ 0 := by positivity
  have nx' : Continuous (nx j) := by unfold nx; fun_prop (disch:=aesop)
  have ny' : Continuous (ny j) := by unfold ny; fun_prop (disch:=aesop)
  have nu' : Continuous (nu j) := by unfold nu; fun_prop
  have nw' : Continuous (nw j) := by unfold nw; fun_prop
  have a' : Continuous (a j) := by unfold a; fun_prop
  have t' : Continuous (t j) := by unfold t; fun_prop
  have hr : Continuous (root j) := by unfold root; fun_prop
  have hl0 : Continuous (lam0 j) := (hr.add t').div a' (fun s => (ha s).ne')
  have hl1 : Continuous (lam1 j) := (hr.sub t').div a' (fun s => (ha s).ne')
  have hs := (stretch_smooth false).continuous
  have hZ : Continuous (uncurry (Z j)) := by unfold Z R0 step uncurry; fun_prop
  have hD : Continuous (uncurry (D j)) := by unfold D uncurry; fun_prop
  have hl : Continuous (uncurry (lam j)) := by unfold lam uncurry; fun_prop
  have hk : Continuous (uncurry (K j b)) := by unfold K k U W Aux.shift uncurry; fun_prop
  have hj : Continuous (uncurry (Jlog j)) :=
    (continuous_const.mul hl).div (continuous_const.add (continuous_snd.pow 2)) (fun y => h1 y.2)
  have ht : Continuous (fun z : ℝ × ℝ => (clip z.1,z.2)) := by unfold clip; fun_prop
  have hlog {f : ℝ × ℝ → ℝ} (hc : Continuous f) {k : ℝ} (hn : 0 < k) :
      Continuous (fun z => Real.log (max k (f z))) :=
    (continuous_const.max hc).log (fun z => (hn.trans_le (le_max_left _ _)).ne')
  have hg : 0 < 1/G^2 := one_div_pos.mpr (pow_pos G_pos 2)
  exact (((hlog (hZ.comp ht) hg).neg.sub ((hlog (hk.comp ht) hg).div_const _)).sub
    (continuous_const.mul (hlog (hj.comp ht) (show (0:ℝ) < 1/10^6 by norm_num))))

theorem unclip_aux (h : w ∈ Set.Ioo (0:ℝ) M)
    (hz : 1/G^2 < Z j w u) (hk : 1/G^2 < K j b w u) (hj : 1/10^6 < Jlog j w u)
    (sz : ContinuousAt (uncurry (Z j)) (w,u)) (sk : ContinuousAt (uncurry (K j b)) (w,u))
    (sj : ContinuousAt (uncurry (Jlog j)) (w,u)) :
    uncurry (raw j b) =ᶠ[𝓝 (w,u)] uncurry (B j b) := by
  have hw : ContinuousAt (fun z : ℝ × ℝ => z.1) (w,u) := by fun_prop
  filter_upwards [hw.eventually (Ioo_mem_nhds h.1 h.2),sz.eventually (lt_mem_nhds hz),
    sk.eventually (lt_mem_nhds hk),sj.eventually (lt_mem_nhds hj)] with y hy hz' hk' hj'
  change raw j b y.1 y.2 = B j b y.1 y.2
  change 1/G^2 < Z j y.1 y.2 at hz'
  change 1/G^2 < K j b y.1 y.2 at hk'
  change 1/10^6 < Jlog j y.1 y.2 at hj'
  rw [B,clip,min_eq_right hy.2.le,max_eq_right hy.1.le,max_eq_right hz'.le,
    max_eq_right hk'.le,max_eq_right hj'.le,raw]
  ring

theorem smooth_aux (ha : 0 < a j u) (hr : 0 < root j u) (hd : 0 < D j w u) :
    ContDiffAt ℝ 2 (uncurry (Z j)) (w,u) ∧ ContDiffAt ℝ 2 (uncurry (K j b)) (w,u) ∧
      ContDiffAt ℝ 2 (uncurry (Jlog j)) (w,u) := by
  have hx : ContDiffAt ℝ 2 (nx j) u := by unfold nx; fun_prop (disch:=positivity)
  have hy : ContDiffAt ℝ 2 (ny j) u := by unfold ny; fun_prop (disch:=positivity)
  have hu : ContDiffAt ℝ 2 (nu j) u := by unfold nu; fun_prop
  have hw : ContDiffAt ℝ 2 (nw j) u := by unfold nw; fun_prop
  have ht : ContDiffAt ℝ 2 (t j) u := by unfold t; fun_prop
  have ha' : ContDiffAt ℝ 2 (a j) u := by unfold a; fun_prop
  have hr' : ContDiffAt ℝ 2 (root j) u :=
    ((ht.pow 2).add (ha'.mul contDiffAt_const)).sqrt (Real.sqrt_pos.mp hr).ne'
  have h0 : ContDiffAt ℝ 2 (lam0 j) u := (hr'.add ht).div ha' ha.ne'
  have h1 : ContDiffAt ℝ 2 (lam1 j) u := (hr'.sub ht).div ha' ha.ne'
  have hs := stretch_smooth false
  have hZ : ContDiffAt ℝ 2 (uncurry (Z j)) (w,u) := by unfold Z R0 step uncurry; fun_prop
  have hD : ContDiffAt ℝ 2 (uncurry (D j)) (w,u) := by
    have he : 1-d^2+d^2*(ny j u)^2-Z j w u ≠ 0 := (Real.sqrt_pos.mp hd).ne'
    unfold D uncurry
    fun_prop (disch:=assumption)
  have hl : ContDiffAt ℝ 2 (uncurry (lam j)) (w,u) := by unfold lam uncurry; fun_prop
  refine ⟨hZ,?_,?_⟩
  · unfold K k U W Aux.shift uncurry
    fun_prop
  · unfold Jlog uncurry
    fun_prop (disch:=positivity)

end
end Annular77.Energy

/-! # Local deficit on the two annular charts -/
namespace Annular77.Energy
open Quartic77.Fixed Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {w u : ℝ} {j b : Bool}

theorem continuous (j b : Bool) : Continuous (uncurry (B j b)) :=
  continuous_aux j b (fun u => lt_of_lt_of_le (by norm_num) (Coords.a_bounds j u).1)

theorem args_smooth (h : tile j w u) :
    ContDiffAt ℝ 2 (uncurry (Z j)) (w,u) ∧ ContDiffAt ℝ 2 (uncurry (K j b)) (w,u) ∧
      ContDiffAt ℝ 2 (uncurry (Jlog j)) (w,u) :=
  smooth_aux (lt_of_lt_of_le (by norm_num) (Coords.a_bounds j u).1)
    (lt_of_lt_of_le (by norm_num) (Coords.root_lower j u))
    (lt_of_lt_of_le (by norm_num) (Coords.D_bounds (tile_strip h)).1)

theorem unclip (h : tile j w u) : uncurry (raw j b) =ᶠ[𝓝 (w,u)] uncurry (B j b) := by
  obtain ⟨hz,hk,hj⟩ := Coords.inside (b:=b) h
  obtain ⟨sz,sk,sj⟩ := args_smooth (b:=b) h
  exact unclip_aux (tile_open h) hz hk hj sz.continuousAt sk.continuousAt sj.continuousAt

theorem smooth (h : tile j w u) : ContDiffAt ℝ 2 (uncurry (B j b)) (w,u) := by
  obtain ⟨hz,hk,hj⟩ := Coords.inside (b:=b) h
  obtain ⟨sz,sk,sj⟩ := args_smooth (b:=b) h
  have hg : 0 < 1/G^2 := one_div_pos.mpr (pow_pos G_pos 2)
  have hs : ContDiffAt ℝ 2 (uncurry (raw j b)) (w,u) :=
    ((sz.log (hg.trans hz).ne').neg.sub (contDiffAt_const.mul (sk.log (hg.trans hk).ne'))).sub
      (contDiffAt_const.mul (sj.log (lt_trans (by norm_num) hj).ne'))
  exact hs.congr_of_eventuallyEq (unclip h).symm

theorem B_near (h : tile j w u) :
    uncurry (B j false) =ᶠ[𝓝 (w,u)] fun v => - Real.log (Z j v.1 v.2) - Real.log (k j v.1 v.2)/Chart.m := by
  filter_upwards [unclip (b:=false) h] with y hy
  rw [← hy]
  simp only [uncurry,raw,K,ep,Bool.false_eq_true,if_false,zero_mul,sub_zero]
  ring

end
end Annular77.Energy

/-! # Uniform control of the logarithm and its first two derivatives -/
namespace Annular77.Energy
open Peak77.Energy (log_size log_lip log_first log_second log_cost inv_cost)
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
end Annular77.Energy

/-! # Control of the annular deficit from that of its log arguments -/
namespace Annular77.Energy
noncomputable section
open Quartic77.Fixed
set_option autoImplicit false
variable {j : Bool}

theorem cLog {f : FN} (h : Ctrl2 j f (G^3))
    (hp : ∀ b x y, tile j x y → 1/(2*G) ≤ f b x y) : Ctrl2 j (logf f) (G^14) := by
  obtain ⟨hu,hv,hx,hy⟩ := log_ctrl h.smooth h.ctrl0 h.ctrl1 h.ctrl2 hp
  exact ⟨hu,hv,hx,hy⟩

theorem energy_ctrl (hZ : Ctrl2 j (fun _ => Z j) (G^3)) (hK : Ctrl2 j (K j) (G^3))
    (hJ : Ctrl2 j (fun _ => Jlog j) (G^3)) : Ctrl2 j (B j) (G^20) := by
  have hz := cLog hZ fun b _ _ ht =>
    (one_div_le_one_div_of_le G_pos (show G ≤ 2*G by linarith only [G_pos])).trans
      (Coords.range (b:=b) ht).1
  have hk := cLog hK fun b _ _ ht => (Coords.range (b:=b) ht).2.1
  have hj := cLog hJ fun b _ _ ht =>
    (one_div_le_one_div_of_le (by norm_num) (show 100 ≤ 2*G by linarith only [G_ge 2 (by decide)])).trans
      (Coords.range (b:=b) ht).2.2
  have hm : |Chart.m⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr Chart.m_pos)]
    exact inv_le_one_of_one_le₀ (by linarith only [Chart.m_bounds.1])
  have hn := Ctrl2.const (j:=j) hm
  have he := (Ctrl2.ep (j:=j)).mono (show tiny ≤ 1 by linarith only [tiny_small])
  have hw : G^14+8*1*G^14+8*1*G^14 ≤ G^20 := calc
    _ ≤ 18*G^14 := by linarith only [one_le_pow₀ (n:=14) G_one]
    _ ≤ G^15 := G_step (le_trans (by norm_num) (G_ge 2 (by decide))) 14
    _ ≤ _ := G_mono (by decide)
  have hz' : Ctrl2 j (fun _ x y => -Real.log (Z j x y)) (G^14) := by
    have h0 := Ctrl2.const (j:=j) (show |(0:ℝ)| ≤ 0 by norm_num)
    simpa only [zero_sub,zero_add,logf] using h0.sub hz
  have h : Ctrl2 j (raw j) (G^20) := ((hz'.sub (hn.mul hk)).sub (he.mul hj)).mono hw
  exact h.congr fun _ _ _ ht => unclip ht

end
end Annular77.Energy

/-! # The full annular deficit has two controlled derivatives -/
namespace Annular77.Energy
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
end Annular77.Energy
