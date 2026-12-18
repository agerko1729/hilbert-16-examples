import Quartic77.Upper.Chord.AccessPolar
import Quartic77.Upper.Chord.BCompare
import Quartic77.Upper.Chord.BPhysical
import Quartic77.Upper.Chord.BScalarVariation

/-! # Capture through the extended flow from a single point on the orbit -/
namespace Center77.Wider
open Quartic77.Fixed Quartic77.Upper Quartic75.Dynamics Set
open Quartic77.Upper.Clear (dec)
open Center77.Physical (cart deficit location)
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 12500
set_option maxRecDepth 65536
variable {j : Bool} {q : Plane} {h s r : ℝ}
local notation "D" => 2*Real.pi

theorem low : 2/10^4037 < dec 4000 := by
  have ht := Clear.small (n:=4000) (m:=4037) (k:=1) (by decide)
  have hs := Clear.dec_pos 4037
  rw [show 2/10^4037 = 2*dec 4037 by rw [dec,one_div_pow,mul_one_div]]
  rw [pow_one] at ht
  linarith only [ht,hs]

theorem small_radius (h : |r| ≤ 1/10^4042) : A j true s r < 2/10^4037 := by
  cases j
  · obtain ⟨hx,hl,hu,hh⟩ := Shape.start_below_le true s h
    have hc := Energy.B_bottom_below (b:=true) hx hl hu
    simp only [A,offset,Bool.false_eq_true,if_false]
    linarith only [hc,hh]
  · obtain ⟨hx,hl,hu,hh⟩ := Shape.start_above_le true s h
    have hc := Energy.B_bottom_above (b:=true) hx hl hu
    simp only [A,offset,if_true]
    linarith only [hc,hh]

theorem limits : Icc (dec 4000) 31 ⊆ Scalar.launch :=
  fun _ hs => ⟨low.trans_le hs.1,hs.2.trans_lt (by norm_num)⟩

theorem point_polar (hp : Access.Data j q) :
    ∃ s ∈ Icc 0 D, cart j s (R j true s (deficit q)) = q := by
  obtain ⟨s,hs,r,hr,he,hF⟩ := hp.polar
  have hb : dec 4000 ≤ deficit q := by linarith only [hp.bounds.1,Clear.dec_pos 4001]
  have hu : 1/10^4042 ≤ r := by
    by_contra! hn
    have h := small_radius (j:=j) (s:=s) (by rw [abs_of_nonneg hr.1];exact hn.le)
    rw [hF] at h
    exact (low.trans_le hb).not_ge h.le
  have hl := limits (show deficit q ∈ Icc (dec 4000) 31 from ⟨hb,hp.bounds.2.le.trans (by norm_num)⟩)
  refine ⟨s,hs,?_⟩
  rw [R_unique (Scalar.launch_subset hl) ⟨hu,hr.2⟩ hF]
  exact he

theorem crossing (hp : Access.Data j q) (hs : s ∈ Icc 0 D) :
    ∃ k ∈ Icc (dec 4000) 31, Scalar.flow (H j) k s = deficit q := by
  have hw : dec 4000 ≤ 31 := by
    have h : dec 4000 ≤ 1 := by simpa only [dec,pow_zero] using Clear.dec_le (n:=0) (m:=4000) (by decide)
    linarith only [h]
  let f := fun t => Scalar.flow (H j) t s
  have C := bounds j
  have hy := Physical.time_mem hs
  have hc : ContinuousOn f (Icc (dec 4000) 31) :=
    fun _ ht => (Scalar.label_cont C (limits ht) hy).continuousWithinAt
  have ht : tiny ≤ dec 4001 := by rw [dec,one_div_pow]; exact tiny_le 4001 (by decide)
  have hv (t : ℝ) (hu : t ∈ Icc (dec 4000) 31) : |f t - t| ≤ dec 4001 :=
    (Scalar.drift C (limits hu) hy).trans ht
  apply intermediate_value_Icc hw hc
  have hl := (abs_le.mp (hv _ ⟨le_rfl,hw⟩)).2
  have hr := (abs_le.mp (hv _ ⟨hw,le_rfl⟩)).1
  exact ⟨by linarith only [hp.bounds.1,hl],by linarith only [hp.bounds.2,hr,Access.dec_margin.2]⟩

theorem catches (hp : Access.Data j q) :
    ∃ k ∈ Icc (dec 4000) 31, ∃ s ∈ Icc 0 D, Physical.path j k s = Aux.fromPlane q := by
  obtain ⟨s,hs,hx⟩ := point_polar hp
  obtain ⟨k,hk,he⟩ := crossing hp hs
  refine ⟨k,hk,s,hs,?_⟩
  rw [Physical.path,Physical.radius,he,location,hx]

end
end Center77.Wider
