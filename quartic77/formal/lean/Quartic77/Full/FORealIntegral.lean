import Quartic77.Full.FORealRooted

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter MeasureTheory
open scoped Topology
variable {f g : ℝ → ℝ → ℝ} {x y w κ : ℝ}

def arc (f : ℝ → ℝ → ℝ) (x y w : ℝ) := ∫ j in x..y, f j w
def Smooth (f : ℝ → ℝ → ℝ) (w : ℝ) := ∀ᶠ z in 𝓝 w, ∀ j, ContDiffAt ℝ 1 (uncurry f) (j,z)

lemma Smooth.cont (hf : Smooth f w) : Continuous (fun j => f j w) :=
  continuous_iff_continuousAt.mpr (fun j => (d1_has (hf.self_of_nhds j).differentiableAt_one).continuousAt)
lemma Smooth.diff (hf : Smooth f w) (j : ℝ) : DifferentiableAt ℝ (f j) w :=
  (d2_has (hf.self_of_nhds j).differentiableAt_one).differentiableAt
lemma Smooth.sub (hf : Smooth f w) (hg : Smooth g w) : Smooth (fun j z => f j z-g j z) w := by
  filter_upwards [hf,hg] with z hz hu j
  exact (hz j).sub (hu j)
lemma Smooth.pull (hf : Smooth f w) (P : Box) : Smooth (fun j z => P.i*f (P.t j) z) w := by
  filter_upwards [hf] with z hz j
  have hp : ContDiffAt ℝ 1 (fun v : ℝ×ℝ => (P.t v.1,v.2)) (j,z) := by unfold Box.t;fun_prop
  exact contDiffAt_const.mul ((hz (P.t j)).comp (f:=fun v : ℝ×ℝ => (P.t v.1,v.2)) (j,z) hp)
lemma Smooth.level (hf : ∀ t h, h∈strip → ContDiffAt ℝ 1 (uncurry f) (t,h)) (hw : H w∈strip) :
    Smooth (fun j z => f j (H z)) w := by
  filter_upwards [H_event hw] with z hz j
  have hp : ContDiffAt ℝ 1 (fun v : ℝ×ℝ => (v.1,H v.2)) (j,z) := by unfold H;fun_prop
  exact (hf _ _ hz).comp (j,z) hp

lemma smooth_d (hf : ContDiff ℝ 2 (uncurry f)) (w : ℝ) : Smooth (d1 f) w :=
  Eventually.of_forall (fun _ _ => d1_smooth hf.contDiffAt)

lemma Smooth.arc_der (hf : Smooth f w) (hxy : x ≤ y) :
    HasDerivAt (arc f x y) (arc (d2 f) x y w) w := by
  have he : ∀ᶠ z in 𝓝 w, Quartic77.Leibniz.Regular (fun _ => x) (fun _ => y) (fun v j => f j v) z := by
    filter_upwards [hf] with z hz
    refine ⟨contDiffAt_const,contDiffAt_const,hxy,fun j _ => ?_⟩
    exact (hz j).comp (f:=fun p : ℝ×ℝ => (p.2,p.1)) (z,j) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hd := Quartic77.Leibniz.hasDerivAt he
  simp only [deriv_const,zero_mul,sub_zero,zero_add] at hd
  exact hd

lemma arc_small (hx : x∈span) (hy : y∈span) (hf : ∀ j∈span, |f j w| ≤ κ) :
    |arc f x y w| ≤ 2*κ := by
  have hv : |arc f x y w| ≤ κ*|y-x| := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun j => f j w) (fun _ hz => hf _ (ordConnected_Icc.uIcc_subset hx hy (uIoc_subset_uIcc hz)))
  have hm : |y-x| ≤ 2 := abs_le.mpr ⟨by linarith only [hx.2,hy.1],by linarith only [hx.1,hy.2]⟩
  linarith only [hv,mul_le_mul_of_nonneg_left hm ((abs_nonneg _).trans (hf _ hx))]

lemma Smooth.arc_size (hf : Smooth f w) (hx : x∈span) (hy : y∈span) (hxy : x≤y)
    (he : ∀ j∈span, Size κ (f j) w) : Size (2*κ) (arc f x y) w := by
  refine ⟨arc_small hx hy (fun j hj => (he j hj).val),?_⟩
  rw [(hf.arc_der hxy).deriv]
  exact arc_small hx hy (fun j hj => (he j hj).der)

end CertReal

end
end Full77
