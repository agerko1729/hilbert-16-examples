import Quartic77.Upper.Full.FocusEstimate
import Quartic77.Upper.Full.FocusMeasured
import Quartic77.Upper.NullRule

/-! Exclusion of any periodic orbit in the innermost square. -/
namespace Whole77.Focus
open Quartic77.Fixed Function Quartic75.Dynamics Set
open Quartic77.Upper (Loop ChartLoop)
open Quartic77.Upper.Null (Rule)
noncomputable section
set_option autoImplicit false

theorem Signed.L3pos {u w : ℝ} (h : Signed u w) : 0 < Fn.L3 eps u w :=
  mul_pos (pow_pos h.wall _) h.wall

theorem differential_rule : Rule (-tau) tau (-tau) tau (-1) A B ay v := by
  have he : -tau < tau := by linarith only [tp]
  refine ⟨he,he,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Fn.contA eps).continuousOn.div (Fn.contD eps).continuousOn
      (fun _ hz => (signed hz.1 hz.2).regular.ne')
  · exact (Fn.contJN eps).continuousOn.div (Fn.contD eps).continuousOn
      (fun _ hz => (signed hz.1 hz.2).regular.ne')
  · exact (((Fn.contAW eps).mul (Fn.contD eps)).sub ((Fn.contA eps).mul (Fn.contDW eps))).continuousOn.div
      ((Fn.contD eps).pow 2).continuousOn (fun _ hz => pow_ne_zero _ (signed hz.1 hz.2).regular.ne')
  · exact (Fn.contNU eps).continuousOn.div (Fn.contL3 eps).continuousOn
      (fun _ hz => (signed hz.1 hz.2).L3pos.ne')
  · intro u hu w hw
    exact (Fn.derAw eps u w).div (Fn.derDw eps u w) (signed hu hw).regular.ne'
  · intro u hu w hw
    have h := signed (Ioo_subset_Icc_self hu) hw
    refine ⟨bx u w,(Fn.derJNu eps u w).div (Fn.derDu eps u w) h.regular.ne',?_⟩
    have hc : bx u w-ay u w = Fn.sg eps u w*Fn.ll eps u w*Fn.C eps u w/(Fn.D eps u w)^2 := by
      rw [bx,ay,←Fn.form_curl]
      ring
    have hp : 0 < Fn.sg eps u w := sigma_pos
    rw [hc]
    exact mul_pos_of_neg_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp h.wall) h.curl) (pow_pos h.regular 2))
  · intro w hw
    have hd (u : ℝ) (hu : u∈span) : HasDerivAt (fun r => v r w)
        ((Fn.ll eps u w)^2*Fn.speed eps u w/(Fn.L3 eps u w)^2) u := by
      rw [←Fn.speed_eq]
      exact (Fn.derNUu eps u w).div (Fn.derL3u eps u w) (signed hu hw).L3pos.ne'
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    intro u hu
    have h := signed (interior_subset hu) hw
    rw [(hd u (interior_subset hu)).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos h.wall _) h.speed) (pow_pos h.L3pos _)

theorem axes_small {x y : ℝ} (hx : |x| < core) (hy : |y| < core) :
    |Aux.U x y| < tau ∧ |Aux.W x y| < tau := by
  have hc : |(Data.c:ℝ)| ≤ 1 := by exact_mod_cast Data.c_size
  have he : |(Data.e:ℝ)| ≤ 1 := by exact_mod_cast Data.e_size
  have hi : 1*core+1*core < tau := by linarith only [factor_small]
  exact ⟨(Full77.ArcSize.minus (Full77.ArcSize.prod hc hx.le) (Full77.ArcSize.prod he hy.le)).trans_lt hi,
    (Full77.ArcSize.plus (Full77.ArcSize.prod he hx.le) (Full77.ArcSize.prod hc hy.le)).trans_lt hi⟩

theorem exclude {Γ : Set Plane} (l : ChartLoop Γ) (h : ∀ t, |l.x t| < core ∧ |l.y t| < core) : False := by
  have ht (t : ℝ) := axes_small (h t).1 (h t).2
  apply differential_rule.avoid (axes l)
  · intro t
    change ((axes l).z t).1∈Ioo _ _
    rw [axes_u]
    exact abs_lt.mp (ht t).1
  · intro t
    change ((axes l).z t).2∈Icc _ _
    rw [axes_w]
    exact abs_le.mp (ht t).2.le
  · intro t
    exact ⟨1,by norm_num,by rw [one_mul];exact (measured l t).1⟩
  · have hz (t : ℝ) : Quartic77.Upper.Null.form₀ (axes l) A B t = 0 := (measured l t).2
    simp only [hz,intervalIntegral.integral_zero]

end
end Whole77.Focus

namespace Whole77.High
open Quartic77.Fixed Quartic75.Dynamics
variable {Γ : Set Plane} {l : Quartic77.Upper.ChartLoop Γ} {j : ℝ}

theorem depth (H : High l j) : scale 1400 < -Chart.T-level l j :=
  lt_of_not_ge (fun hd => Focus.exclude l (H.central hd))

theorem reduction (H : High l j) (h : Γ ∉ Full77.Upper.found) :
    1/10^22 < level l j ∧ scale 1400 < -Chart.T-level l j ∧
      |Full77.Scalar.nominal F (level l j)| ≤ scale 1419 :=
  ⟨lt_of_not_ge (fun he => h (H.contact he)),H.depth,H.bounded H.depth.le⟩

end Whole77.High
