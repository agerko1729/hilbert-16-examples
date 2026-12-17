import Quartic77.Upper.Full.Samples
import Quartic77.Upper.Full.Extend

namespace Full77.Upper
open CertReal Set
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 620
variable {j w x : ℝ} {P : Table.Box} {k : Table.Label}

theorem bridge_range (hw : w∈bridge) (hx : x∈Icc (0:ℝ) w) : |x| ≤ Level.R :=
  (abs_of_nonneg hx.1).le.trans (hx.2.trans (hw.2.trans (by norm_num [Level.R])))

theorem bridge_band (hw : w∈bridge) : H w∈band := by
  unfold H a
  constructor <;> linarith only [hw.1,hw.2]

theorem extended_safe (h : P.Sized) (hw : w∈bridge) (hx : x∈Icc (0:ℝ) w) (hj : j∈span) :
    SafeAt (P.real.t j) (P.real.lam j x) := by
  have hd (y : ℝ) : DifferentiableAt ℝ (P.real.lam j) y := diffW (Level.smooth P.L)
  have he (y : ℝ) (hy : y∈Icc (0:ℝ) w) : |deriv (P.real.lam j) y| ≤ 1/10^27 :=
    (h.speed hj).size (bridge_range hw hy)
  have ha : |P.real.lam j x-P.real.lam j 0| ≤ 1/10^27*|x-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ => hd y) he (convex_Icc _ _)
      ⟨le_rfl,zero_le_one.trans hw.1⟩ hx
  rw [sub_zero,abs_of_nonneg hx.1] at ha
  have ht := h.ordered.t_mem hj
  have hr : |1+(P.real.t j)^2| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [ht.1,ht.2]
  have hu : |P.real.lam j x-P.real.lam j 0| ≤ 1/1000 := by linarith only [ha,hx.2,hw.2]
  have hv := abs_le.mp (ArcSize.prod hu hr)
  have hz := abs_le.mp (Table.Box.center_size h.center hj)
  exact proposed_safe ht ⟨by linarith only [hz.1,hv.1],by linarith only [hz.2,hv.2]⟩

theorem extended_panel (h : Table.Samples P k) (hp : P.Sized) (hk : Level.LabelBound k.real)
    (hw : w∈bridge) (hx : x∈Icc (0:ℝ) w) : Panel P.real k.real x (slack w) := by
  have hu := h.valid hp hk
  have hy := bridge_range hw hx
  have hz : slack w/10^11 ≤ slack w := by linarith only [(slack_bounds hw).1]
  refine ⟨hu.order,hu.lam_smooth,hu.A_smooth,hu.F_smooth,fun _ hj => extended_safe hp hw hx hj,
    fun _ hj => (hp.bound hj).ld.size hy,?_,?_,?_,?_,?_,?_⟩
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj => (hp.bound hj).A.size hy
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj => (hp.bound hj).Ad.size hy
  · rw [show (10:ℝ)^6=1000000 by norm_num]
    exact fun _ hj => (hp.bound hj).Fd.size hy
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.turn j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.turn_node (u:ℤ) (abs_le.mpr hj) (h u hu).1
    exact (extend ((hp.bound hj).turn) hw hx hn).trans hz
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.gauge j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.gauge_node (u:ℤ) (abs_le.mpr hj) (h u hu).2.1
    exact (extend ((hp.bound hj).gauge) hw hx hn).trans hz
  · intro j hj
    have hn (u : ℕ) (hu : u < 24) : |P.real.score k.real j u| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using P.score_node k (u:ℤ) (abs_le.mpr hj) (h u hu).2.2
    exact (extend ((hp.bound hj).score hk) hw hx hn).trans hz

theorem extended_anchor (hw : w∈bridge) : |Tab3.box.real.energyErr 0 w| ≤ 5*slack w := by
  let P := Tab3.box.real
  have h₀ := Tab3.anchor.node
  have hv (x : ℝ) (hx : x∈Icc (0:ℝ) w) : Panel P Tab.label.real x (slack w) :=
    extended_panel Tab3.tests Tab3.sized Tab.bound hw hx
  have hg (x : ℝ) (hx : x∈Icc (0:ℝ) w) : DifferentiableAt ℝ (P.energyErr 0) x :=
    (d2_has (((hv x hx).energy_smooth h₀).differentiableAt (by norm_num))).differentiableAt
  have hd (x : ℝ) (hx : x∈Icc (0:ℝ) w) : |deriv (P.energyErr 0) x| ≤ slack w/10^11 := by
    have h := hv x hx
    have hb (i : ℕ) (hi : i<24) : |Tab3.box.real.anchor 0 i| ≤ 1/10^610 := by
      simpa only [Int.cast_natCast] using Tab3.box.anchor_node (i:ℤ) (Tab3.anchors i hi)
    have hc := extend (Tab3.sized.bound h₀).anchor hw hx hb
    calc
      _ ≤ P.factor 0 x * |d2 P.energyErr 0 x| :=
        le_mul_of_one_le_left (abs_nonneg _) (h.factor h₀)
      _ = |P.anchor 0 x| := by
        rw [←abs_of_nonneg (zero_le_one.trans (h.factor h₀)),←abs_mul,h.factor_w h₀,abs_neg]
      _ ≤ _ := hc
  have hp := zero_le_one.trans hw.1
  have he : |P.energyErr 0 w-P.energyErr 0 0| ≤ (slack w/10^11)*|w-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le hg hd (convex_Icc _ _) ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩
  rw [sub_zero,abs_of_nonneg hp] at he
  have hn := (slack_bounds hw).1
  have hu := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ slack w by linarith only [hn])
  have hzero : |P.energyErr 0 0| ≤ 5*tol :=
    (Tab3.anchor.energy (Tab3.tests.valid Tab3.sized Tab.bound) (by norm_num [wide])).val
  unfold tol at hzero
  change |P.energyErr 0 w| ≤ _
  linarith only [he,hu,hn,hzero,abs_sub_abs_le_abs_sub (P.energyErr 0 w) (P.energyErr 0 0)]

end
end Full77.Upper
