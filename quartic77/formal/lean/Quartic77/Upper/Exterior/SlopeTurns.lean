import Quartic77.Upper.Exterior.SlopeFlow

/-!
# From axis residuals to errors in the two turning points

The numerator of the U radicand is concave. A wall contact
between the turns provides a uniform strict lower bound there.
The ordered secants then control the location of either turn.
-/
namespace Lower77.Flow
open Quartic77.Fixed Set
open PK77.Move (gap)
noncomputable section
set_option autoImplicit false
variable {F x y z ε : ℝ}
local notation "m" => Chart.m

def T (F x : ℝ) := gap x-kAt F x

theorem T_der (F : ℝ) (hp : 0 < x) : HasDerivAt (T F) (m*kAt F x/x-q) x := by
  apply ((PK77.Move.gap_der x).sub (k_der F hp)).congr_deriv
  ring

private theorem T_anti (hp : 0 < x) (h : x ≤ y) : deriv (T F) y ≤ deriv (T F) x := by
  rw [(T_der F hp).deriv,(T_der F (hp.trans_le h)).deriv]
  exact sub_le_sub_right (div_le_div₀ (mul_nonneg Chart.m_pos.le (Peak77.Nominal.kAt_pos _ _).le)
    (mul_le_mul_of_nonneg_left (k_anti F hp h) Chart.m_pos.le) hp h) _

private theorem secant (hp : 0 < x) (hu : x ≤ y) (hv : y ≤ z) :
    (T F z-T F y)*(y-x) ≤ (T F y-T F x)*(z-y) := by
  rcases hu.eq_or_lt with rfl|hu
  · simp
  rcases hv.eq_or_lt with rfl|hv
  · simp
  obtain ⟨a,ha,he⟩ := exists_deriv_eq_slope (T F) hu
    (fun _ h => (T_der F (hp.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => (T_der F (hp.trans h.1)).differentiableAt.differentiableWithinAt)
  obtain ⟨b,hb,hf⟩ := exists_deriv_eq_slope (T F) hv
    (fun _ h => (T_der F ((hp.trans hu).trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => (T_der F ((hp.trans hu).trans h.1)).differentiableAt.differentiableWithinAt)
  have h := T_anti (F:=F) (hp.trans ha.1) (ha.2.trans hb.1).le
  rw [he,hf] at h
  exact (div_le_div_iff₀ (sub_pos.mpr hv) (sub_pos.mpr hu)).mp h

theorem delta_big : 9 < delta := by
  change 9 < q-p
  linarith only [Peak77.p_bounds.2,Peak77.q_bounds.1]

theorem wall_margin (hs : x ≤ Low77.epX false) : wallU x ≤ -15/1000 := by
  have hx : x ≤ -123/1000 := by linarith only [hs,Low77.ep_left.2]
  have hc := mul_le_mul_of_nonneg_left hx Peak77.Coords.c_pos.le
  have he := mul_le_mul Peak77.e_sharp.2 Peak77.d_sharp.2
    (show 0 ≤ d by linarith only [Peak77.d_sharp.1]) (by norm_num)
  change c*x-e*(-d) ≤ _
  linarith only [hc,he,Peak77.c_sharp.1]

theorem wall_pos (ht : Good F) : 1/500 ≤ T F (Z F) := by
  have hs := ht.contacts
  have hu := (Peak77.Nominal.axis_eq (u:=wallU (l F)) (w:=wallW (l F)) hs.left.2 hs.lo).1
  change Real.sqrt (rad true F (Z F)) = |wallU (l F)| at hu
  have hr := (ht.span ⟨le_rfl,ht.order.2.1.le⟩).2
  have hz := Real.sq_sqrt hr.le
  rw [hu,sq_abs] at hz
  change wallU (l F)^2 = T F (Z F)/delta at hz
  rw [←(eq_div_iff (by linarith only [delta_big] : delta ≠ 0)).mp hz]
  have hl := wall_margin (hs.order.trans ht.right).le
  have hm := mul_le_mul_of_nonneg_left delta_big.le (sq_nonneg (wallU (l F)))
  nlinarith only [hl,hm]

theorem b_lt (ht : Good F) : b F < 1 := by
  have hi := ht.turns.hi
  have hp := Peak77.Nominal.kAt_pos F (b F)
  have hs : 0 < q*(1-b F) := by linarith only [hi,hp]
  exact sub_pos.mp (pos_of_mul_pos_right hs Peak77.Coords.q_pos.le)

theorem lower_close (ht : Good F) (hx : 0 < x) (hy : x ≤ Z F) (he : |T F x| ≤ ε) :
    |a F-x| ≤ 500*ε := by
  have hu := ht.turns.pos
  have hv := ht.order.1.le
  have hr := wall_pos ht
  have hw : T F (a F) = 0 := sub_eq_zero.mpr ht.turns.lo
  have hd := sub_nonneg.mpr hv
  have hk : Z F-a F ≤ 1 := by linarith only [hu,ht.order.2.1,ht.order.2.2,b_lt ht]
  have hg := mul_le_of_le_one_right ((abs_nonneg _).trans he) hk
  rcases le_total (a F) x with hl|hl
  · have hs := secant (F:=F) hu hl hy
    rw [hw] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hs,hg,mul_le_mul_of_nonneg_right (abs_le.mp he).2 hd,
      mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)]
  · have hs := secant (F:=F) hx hl hv
    rw [hw] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hs,hg,mul_le_mul_of_nonneg_right (abs_le.mp he).1 hd,
      mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)]

theorem upper_close (ht : Good F) (hy : Z F ≤ x) (he : |T F x| ≤ ε) :
    |b F-x| ≤ 500*ε := by
  have hu : 0 < Z F := ht.contacts.left.1
  have hv := (ht.order.2.1.trans ht.order.2.2).le
  have hr := wall_pos ht
  have hw : T F (b F) = 0 := sub_eq_zero.mpr ht.turns.hi
  have hd := sub_nonneg.mpr hv
  have hk : b F-Z F ≤ 1 := by linarith only [hu,b_lt ht]
  have hg := mul_le_of_le_one_right ((abs_nonneg _).trans he) hk
  rcases le_total (b F) x with hl|hl
  · have hs := secant (F:=F) hu hv hl
    rw [hw] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hs,hg,mul_le_mul_of_nonneg_right (abs_le.mp he).1 hd,
      mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)]
  · have hs := secant (F:=F) hu hy hl
    rw [hw] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hs,hg,mul_le_mul_of_nonneg_right (abs_le.mp he).2 hd,
      mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)]

end
end Lower77.Flow
