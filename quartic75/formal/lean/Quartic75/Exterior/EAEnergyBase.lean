import Quartic75.Exterior.EAData

/-! # The clipped deficit and its smooth local representative -/
namespace Annular75.Energy
open Quartic75 Function Filter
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
end Annular75.Energy
