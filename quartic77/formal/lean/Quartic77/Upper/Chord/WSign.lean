import Quartic77.Upper.Chord.WSlope
import Quartic77.Upper.Chord.WPos
import Quartic77.Upper.Chord.WMass
import Quartic77.Upper.Chord.WGrad
import Quartic77.Upper.Chord.ContactCount

/-! # No additional divided returns through deficit 9/10000 -/
namespace Quartic77.Chord.Wide
open Fixed Fixed.Dyadic Center77.Nominal Set
noncomputable section
set_option exponentiation.threshold 512
variable {x h t : ℝ}

theorem Radius.grad_est (r : Radius t) (hx : x ∈ Icc (L (t^2)) (R (t^2)))
    (he : Contact.height x = Chart.T-t^2) : grad x ≤ -1000*t^20 :=
  grad_bound r.lo (r.lower hx he) ((r.span hx).trans r.hi.le)

theorem Radius.der (r : Radius t) : 0 ≤ deriv test (t^2) := by
  have he := (endpoints r.mem).contacts
  have hw := slope_radius (C:=1000*t^20) r.mem (fun _ hx =>
    (rect_chord r.mem hx).patch.near.weighted (by linarith only [r.lo]) r.hi.le (r.span hx) (r.depth hx))
  rw [grad_eq,grad_eq] at hw
  have ha := mul_le_mul_of_nonpos_left (r.grad_est ⟨le_rfl,he.ab.le⟩ he.left)
    (sub_nonpos.mpr he.a_lt.le)
  have hb := mul_le_mul_of_nonneg_left (r.grad_est ⟨he.ab.le,le_rfl⟩ he.right)
    (sub_nonneg.mpr he.b_gt.le)
  linarith only [(abs_le.mp hw).1,ha,hb]

theorem start : Exact.outerHeight = (99/10^10)^2 := by norm_num [Exact.outerHeight,energy,speed]

theorem positive (hl : Exact.outerHeight ≤ h) (hh : h ≤ 9/10000) : 1/10^410 < test h := by
  have hr (x : ℝ) (hx : x ∈ Icc Exact.outerHeight h) : x ∈ band :=
    ⟨lt_of_lt_of_le (by rw [start]; positivity) hx.1,(hx.2.trans hh).trans_lt (by norm_num [rad])⟩
  have hm : MonotoneOn test (Icc Exact.outerHeight h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (local_deriv (hr x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (local_deriv (hr x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have ht := interior_subset hx
    have hp : Radius (Real.sqrt x) := by
      constructor
      · rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 99/10^10)]
        exact Real.sqrt_le_sqrt (start.symm.trans_le ht.1)
      · rw [← Real.sqrt_sq rad_pos.le]
        exact Real.sqrt_lt_sqrt (hr x ht).1.le (hr x ht).2
    rw [← Real.sq_sqrt (hr x ht).1.le]
    exact hp.der
  have he : tenth.window.right ≤ Exact.outerHeight := by
    rw [Exact.tenth_right,start]; norm_num [energy,speed]
  exact (Exact.after_outer he le_rfl).trans_le (hm ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl)

end
end Quartic77.Chord.Wide

namespace Center77.Upper
open Quartic77.Fixed Quartic77.Chord Set
noncomputable section

theorem wide_count (j : Bool) : (zeros (disp j) (Scalar.launch ∩ Iic (9/10000))).encard ≤ 10 := by
  apply (encard_le_encard ?_).trans (contact_count j)
  rintro x ⟨⟨he,hr⟩,hz⟩
  refine ⟨⟨he,?_⟩,hz⟩
  have ht : 1/G ≤ 1/10^410 := one_div_le_one_div_of_le (by positivity) (G_ge _ (by decide))
  have hs := ((genuine j).small he hz).trans ht
  exact (not_le.mp (fun hn => (Wide.positive hn hr).not_ge (abs_le.mp hs).2)).le

end
end Center77.Upper
