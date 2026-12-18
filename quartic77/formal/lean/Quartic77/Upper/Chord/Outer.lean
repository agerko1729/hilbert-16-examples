import Quartic77.Upper.Chord.Segments

/-! # Exclusion before and after the tenth small chord -/
namespace Quartic77.Chord.Exact
open Set Center77.Nominal Tangency
noncomputable section
set_option exponentiation.threshold 512
variable {x h l r : ℝ}

def bridgeHeight := energy false (8/10)
def outerHeight := energy false (99/100)

private theorem root_bounds (hp : 0 ≤ l) (hr : 0 ≤ r) (hl : l^2 ≤ h) (hu : h ≤ r^2) :
    l ≤ Real.sqrt h ∧ Real.sqrt h ≤ r := by
  constructor
  · rw [←Real.sqrt_sq hp]; exact Real.sqrt_le_sqrt hl
  · rw [←Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt hu

theorem bridge_sign (hl : ninthHeight ≤ h) (hu : h ≤ bridgeHeight) : test h < -(1/10^410) := by
  have he : ninthHeight = (threshold 330)^2 := by norm_num [threshold,ninthHeight,energy,speed]
  have hd : bridgeHeight = (threshold 8000000000)^2 := by norm_num [threshold,bridgeHeight,energy,speed]
  have hr (x : ℝ) (hx : x ∈ Icc ninthHeight h) : x ∈ band false :=
    ⟨lt_of_lt_of_le (by norm_num [ninthHeight,energy,speed]) hx.1,
     (hx.2.trans hu).trans_lt (by norm_num [bridgeHeight,rad,energy,speed])⟩
  have hm : AntitoneOn test (Icc ninthHeight h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (local_deriv (hr x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (local_deriv (hr x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have ht := interior_subset hx
    obtain ⟨ha,hb⟩ := root_bounds (by norm_num [threshold]) (by norm_num [threshold])
      (he.symm.trans_le ht.1) ((ht.2.trans hu).trans_eq hd)
    rw [← Real.sq_sqrt (hr x ht).1.le]
    exact gap_sign ha hb
  exact (hm ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl).trans_lt ninth_negative

theorem before_outer (hl : 8/10 ≤ x) (hu : x ≤ 89/100) :
    1/10^410 < |test (energy false x)| := by
  have hx : 0 < x := by linarith only [hl]
  have he := Size.large.value_error (z:=x)
    ⟨hx,hu.trans (by norm_num [Size.H,Size.X,Size.n])⟩
  have ha := pow_le_pow_left₀ hx.le hu 2
  have hb := pow_le_pow_left₀ (show (0:ℝ) ≤ 8/10 by norm_num) hl 21
  have hc : -40*dm/21 + cm*x^2 ≤ -100000 := by
    unfold dm cm dn cn
    push_cast
    linarith only [ha]
  have hv : shape false x ≤ -900 := by
    change x^21*(-40*dm/21+cm*x^2) ≤ -900
    linarith only [hb,mul_le_mul_of_nonneg_left hc (pow_nonneg hx.le 21)]
  change |scaled false x-shape false x| ≤ 1000/2 at he
  exact scaled_bound hx (by linarith only [(abs_le.mp he).2,hv,neg_le_abs (scaled false x)])

theorem tenth_left : tenth.window.left = energy false (89/100) := by
  change energy false outerWindow.left = _
  rw [outer_endpoints.1]

theorem tenth_right : tenth.window.right = energy false (91/100) := by
  change energy false outerWindow.right = _
  rw [outer_endpoints.2.1]

theorem tenth_positive : 1/10^410 < test tenth.window.right := by
  have h := tenth.scaled_signs.2
  rw [tenth.scaled_eq ⟨tenth.tests.width.le,le_rfl⟩] at h
  change outerWindow.tol/2 < outerWindow.dir * (factor false*test tenth.window.right) at h
  rw [outer_endpoints.2.2.1,outer_endpoints.2.2.2,one_mul] at h
  change 1000/2 < 10^184*test tenth.window.right at h
  linarith only [h]

theorem after_outer (hl : tenth.window.right ≤ h) (hu : h ≤ outerHeight) :
    1/10^410 < test h := by
  have he : tenth.window.right = (threshold 9100000000)^2 := by
    rw [tenth_right]; norm_num [threshold,energy,speed]
  have hd : outerHeight = (threshold 9900000000)^2 := by norm_num [threshold,outerHeight,energy,speed]
  have hr (x : ℝ) (hx : x ∈ Icc tenth.window.right h) : x ∈ band false :=
    ⟨lt_of_lt_of_le (by rw [he];norm_num [threshold]) hx.1,
     (hx.2.trans hu).trans_lt (by norm_num [outerHeight,rad,energy,speed])⟩
  have hm : MonotoneOn test (Icc tenth.window.right h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (local_deriv (hr x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (local_deriv (hr x (interior_subset hx))).differentiableAt.differentiableWithinAt)
    intro x hx
    have ht := interior_subset hx
    obtain ⟨ha,hb⟩ := root_bounds (by norm_num [threshold]) (by norm_num [threshold])
      (he.symm.trans_le ht.1) ((ht.2.trans hu).trans_eq hd)
    rw [← Real.sq_sqrt (hr x ht).1.le]
    exact after_sign ha hb
  exact tenth_positive.trans_le (hm ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ hl)

theorem outer_locate (hl : ninthHeight ≤ h) (hu : h ≤ outerHeight)
    (hs : |test h| ≤ 1/10^410) : h ∈ tenth.window.closed := by
  rcases le_total h bridgeHeight with ht|ht
  · exact False.elim ((bridge_sign hl ht).not_ge (abs_le.mp hs).1)
  rcases le_total h tenth.window.left with hh|hh
  · have hd : Continuous (energy false) :=
      continuous_iff_continuousAt.mpr (fun x => (energy_deriv false x).continuousAt)
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (8:ℝ)/10 ≤ 89/100 by norm_num)
      hd.continuousOn (show h ∈ Icc _ _ from ⟨ht,hh.trans_eq tenth_left⟩)
    rw [←he] at hs
    exact False.elim ((before_outer hx.1 hx.2).not_ge hs)
  rcases le_total h tenth.window.right with hr|hr
  · exact ⟨hh,hr⟩
  · exact False.elim ((after_outer hr hu).not_ge (abs_le.mp hs).2)

end
end Quartic77.Chord.Exact
