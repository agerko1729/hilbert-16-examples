import Quartic77.Exterior.AnnularTile
import Mathlib.Analysis.Complex.ExponentialBounds
import Quartic77.Exterior.AnnularBasis
import Quartic77.Exterior.AnnularSpeed
import Quartic77.Exterior.AnnularCtrl
import Quartic77.Exterior.AnnularEnergy

/- Adapted to the exponent and geometry of Quartic77 from Quartic75.Exterior.
   Source sections: EAShapeLog, EAShapeSize, EAShapeSupport, EAShapeClip, EAShapeEdge, EAShapeEst, EAShape, EAPolar, EATheta. -/

/-! # Two elementary logarithmic estimates on the annular band -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace Shape
variable {z h : ℝ}

lemma log6 (hz : cut ≤ z) : -Real.log z ≤ 514/100 := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 1/2^37)
    (show (1:ℝ)/2^37 ≤ cut^5 by norm_num [cut])
  rw [one_div,Real.log_inv,Real.log_pow,Real.log_pow] at hh
  simp only [Nat.cast_ofNat] at hh
  have hl := Real.log_two_lt_d9
  norm_num at hl
  linarith only [hh,hl,Real.log_le_log (by norm_num [cut]) hz]

lemma log30 (hk : 1/10^30 ≤ h) : -Real.log h / Chart.m ≤ 1/20 := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 1/2^100)
    (show (1:ℝ)/2^100 ≤ h from le_trans (by norm_num) hk)
  rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hh
  have hl := Real.log_two_lt_d9
  norm_num at hl
  rw [div_le_iff₀ Chart.m_pos]
  linarith only [hh,hl,Chart.m_bounds.1]

lemma mid_band (hz : cut ≤ z) (hk : 1/10^30 ≤ h) :
    -Real.log z - Real.log h / Chart.m ≤ 52/10 := by
  have hh := log30 hk
  rw [neg_div] at hh
  linarith only [hh,log6 hz]

lemma log_G : 100000 ≤ Real.log G := by
  have h : 2 ≤ Real.log 10 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_three,Real.exp_pos 1]
  rw [G,Real.log_pow,Nat.cast_ofNat]
  linarith only [h]

lemma floor_log (hl : -90000 ≤ Real.log (max (1/G^2) h)) : 10^10/G ≤ h := by
  have hk : 0 < max (1/G^2) h :=
    lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ _)
  have he : Real.log (10^10/G) ≤ Real.log (max (1/G^2) h) := by
    rw [Real.log_div (by norm_num) G_pos.ne',Real.log_pow,Nat.cast_ofNat]
    linarith only [log_G,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),hl]
  have h₁ := (Real.log_le_log_iff (div_pos (by norm_num) G_pos) hk).mp he
  have h₂ : 1/G^2 < 10^10/G := by
    apply (div_lt_div_iff₀ (pow_pos G_pos _) G_pos).2
    nlinarith only [G_ten]
  exact (le_max_iff.mp h₁).resolve_left h₂.not_ge
end Shape

end
end Annular77

/-! # Perturbation bounds for the annular coordinates -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma y_size (s : ℝ) (hr : r ∈ rr) : |Y s r| ≤ 7 := by
  have hp : 0 ≤ r := (by norm_num : (0:ℝ) ≤ 1/10^6).trans hr.1
  rw [Y,abs_mul,abs_of_nonneg hp]
  exact (mul_le_of_le_one_right hp (Real.abs_sin_le_one s)).trans (by linarith only [hr.2])

lemma Xpair (j : Bool) (s : ℝ) (hr : r ∈ rr) : PairBound tiny G (X j true s r) (X j false s r) :=
  Fan.pair (y_size s hr)

lemma Xrpair (j : Bool) (s : ℝ) (hr : r ∈ rr) :
    PairBound tiny (2*G) (Xr j true s r) (Xr j false s r) := by
  have h := (Fan.pairY (y_size s hr)).mul (Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s))
  rw [mul_one] at h
  exact h

lemma depth_error (b : Bool) (hy : |y| ≤ 7) : |depth b y-depth false y| ≤ 1/10^12 := by
  cases b
  · rw [sub_self,abs_zero]; norm_num
  · have h := suppressed (m:=1) (n:=1) (by decide)
    rw [pow_one] at h
    exact (Fan.pairDepth hy).close.trans
      (h.trans (one_div_le_one_div_of_le (by positivity) (G_ge 12 (by decide))))

end Shape

end
end Annular77

/-! # Three cases giving uniform radial growth on each nominal half annulus -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

variable {j b : Bool} {s r : ℝ}

theorem A_r_of_tile (ht : tile j (V s r) (X j b s r)) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-Real.cos s) +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*Real.sin s :=
  Polar.radial ((Energy.smooth ht).differentiableAt (by norm_num))

theorem A_s_of_tile (ht : tile j (V s r) (X j b s r)) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(r*Real.sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*Real.cos s) :=
  Polar.angular ((Energy.smooth ht).differentiableAt (by norm_num))

namespace Shape

lemma affine {w u y : ℝ} (ht : tile j w u) (hy : |y| ≤ 3) :
    ∃ (f g : ℝ → ℝ), f 0=w ∧ g 0=u ∧ Path j f g 0 y := by
  let f := fun t => w+(w-w0)*t
  let g := fun t => u+y*t
  have he : f 0=w := by simp [f]
  have hf : g 0=u := by simp [g]
  refine ⟨f,g,he,hf,⟨by rw [he,hf];exact ht,?_,?_,hy⟩⟩
  · rw [he]; exact (hasDerivAt_const_mul (w-w0)).const_add w
  · exact (hasDerivAt_const_mul y).const_add u

lemma thrust_lower {w u y : ℝ} (ht : tile j w u)
    (ha : 55/10 ≤ B j false w u+depth false y) :
    1/2 ≤ thrust j w u (y*fanY false y) + y*depthY false y := by
  obtain ⟨f,g,hf,hg,h⟩ := affine ht (Fan.turn y)
  have hp := Fan.depth_slope y
  rcases le_or_gt w cut with hw|hw
  · have hl := h.outer (by rw [hf];exact hw)
    rw [hf,hg] at hl
    linarith only [hl,hp]
  rcases le_or_gt (k j w u) (1/10^30) with hk|hk
  · have hl := h.inner (by rw [hf];exact hw) (by rw [hf,hg];exact hk)
    rw [hf,hg] at hl
    linarith only [hl,hp]
  have hz := mid_band ((hw.le).trans (Coords.Z_strip (j:=j) (u:=u) (tile_strip ht)).1) hk.le
  rw [Coords.B_nominal ht] at ha
  obtain ⟨hd,he⟩ := Fan.strong (v:=y) (by linarith only [ha,hz])
  have hl := h.frozen (by rw [he,mul_zero]) (by rw [hf];exact hw.le)
  rw [hf,hg] at hl
  linarith only [hl,hd]

theorem grow (ht : tile j (V s r) (X j false s r)) (ha : 55/10 ≤ A j false s r) :
    1/2 ≤ r*d2 (A j false) s r := by
  have hg := thrust_lower (y:=Y s r) ht ha
  rw [A_r_of_tile ht]
  refine hg.trans_eq ?_
  unfold thrust V Xr Y
  ring

end Shape
end
end Annular77

/-! # The common tile for the actual and nominal annular charts -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma clip_strip (w : ℝ) : clip w ∈ Icc 0 M :=
  ⟨le_max_left _ _,max_le (by norm_num [M]) (min_le_left _ _)⟩

lemma logK (hw : w ∈ Icc 0 M) (hu : |u| ≤ 1) :
    Real.log (max (1/G^2) (K j b w u))/Chart.m ≤ 1/10 := by
  have h₁ : 1/G^2 ≤ 1 := (div_le_one (pow_pos G_pos _)).mpr (one_le_pow₀ G_one)
  have h₂ : 1/(2*G) ≤ 1 := (div_le_one (by linarith only [G_pos])).mpr (by linarith only [G_one])
  have h₃ : K j b w u ≤ 14 := by
    have h := (abs_le.mp (Coords.perturbation (j:=j) (b:=b) hw hu)).1
    unfold K
    linarith only [h,h₂,(Coords.k_bounds (j:=j) (u:=u) hw).2]
  have hp := lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ (K j b w u))
  have hu : max (1/G^2) (K j b w u) ≤ 14 := max_le (by linarith only [h₁]) h₃
  rw [div_le_iff₀ Chart.m_pos]
  linarith only [hu,Real.log_le_sub_one_of_pos hp,Chart.m_bounds.1]

lemma logZ (hw : w ∈ Icc 0 M) : Real.log (max (1/G^2) (Z j w u)) ≤ 0 :=
  Real.log_nonpos ((Coords.Z_bounds hw).1.trans (le_max_right _ _))
    (max_le ((div_le_one (pow_pos G_pos _)).mpr (one_le_pow₀ G_one)) (Coords.Z_bounds hw).2)

lemma B_floor (hu : |u| ≤ 1) : -1 ≤ B j b w u := by
  have h₁ := logK (j:=j) (b:=b) (clip_strip w) hu
  have h₂ := logZ (j:=j) (u:=u) (clip_strip w)
  have h₃ := le_of_abs_le (Coords.regular (j:=j) (b:=b) (clip_strip w) hu)
  unfold B
  linarith only [h₁,h₂,h₃]

lemma floor_both (hu : |u| ≤ 1) (hb : B j b w u ≤ 305/10) :
    10^10/G ≤ Z j (clip w) u ∧ 10^9/G ≤ k j (clip w) u := by
  let z := clip w
  have ht : z ∈ Icc 0 M := clip_strip w
  have he := le_of_abs_le (Coords.regular (j:=j) (b:=b) ht hu)
  change -Real.log (max (1/G^2) (Z j z u)) - Real.log (max (1/G^2) (K j b z u))/Chart.m -
    ep b*Real.log (max (1/10^6) (Jlog j z u)) ≤ _ at hb
  change 10^10/G ≤ Z j z u ∧ 10^9/G ≤ k j z u
  constructor
  · exact floor_log (by linarith only [he,hb,logK (j:=j) (b:=b) ht hu])
  · have hl : -31 ≤ Real.log (max (1/G^2) (K j b z u))/Chart.m := by
      linarith only [he,hb,logZ (j:=j) (u:=u) ht]
    have hk := floor_log (h:=K j b z u) (by linarith only [(le_div_iff₀ Chart.m_pos).mp hl,Chart.m_bounds.2])
    have hh := (abs_le.mp (Coords.perturbation (j:=j) (b:=b) ht hu)).1
    unfold K at hk
    rw [show 1/(2*G) = (1/2:ℝ)/G by ring] at hh
    simp only [div_eq_mul_inv] at hh hk ⊢
    linarith only [hh,hk,inv_pos.mpr G_pos]

lemma to_strip (hw : w ∈ Icc 0 M) (hz : 10^10/G ≤ Z j w u) (hk : 10^9/G ≤ k j w u) :
    100/G ≤ w ∧ 100/G ≤ M-w := by
  have hl : 100/G ≤ 1/1000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 5 (by decide)])
  rcases le_total w cut with h|h
  · rw [Coords.Z_small h] at hz
    exact ⟨(div_le_div_of_nonneg_right (by norm_num) G_pos.le).trans hz,
      by unfold M;unfold cut at h;linarith only [h,hl]⟩
  · have ha := Coords.coeff_bounds (j:=j) (u:=u) hw h
    have hb := Coords.J_bounds (j:=j) (u:=u) hw
    have he : k j w u ≤ (M-w)*(550*200) := by
      rw [Coords.k_factored hw h,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ha.2 hb.2 (by linarith only [hb.1]) (by norm_num))
        (sub_nonneg.mpr hw.2)
    unfold cut at h
    refine ⟨by linarith only [h,hl],?_⟩
    simp only [div_eq_mul_inv] at hk ⊢
    linarith only [he,hk,inv_pos.mpr G_pos]

lemma unclipped (hu : |u| ≤ 1) (hb : B j b w u ≤ 305/10) : tile j w u := by
  obtain ⟨hz,hk⟩ := floor_both hu hb
  obtain ⟨ha,hc⟩ := to_strip (clip_strip w) hz hk
  have ht : tile j (clip w) u := ⟨ha,hc,hu⟩
  have h := tile_open ht
  have he : clip w=w := by
    unfold clip at h ⊢
    have h₁ := (lt_max_iff.mp h.1).resolve_left (lt_irrefl 0)
    rw [max_eq_right h₁.le] at h ⊢
    exact min_eq_right ((min_lt_iff.mp h.2).resolve_left (lt_irrefl M)).le
  rw [he] at ht
  exact ht

end Shape

variable {j b : Bool} {s r : ℝ}
theorem A_tile (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) : tile j (V s r) (X j b s r) := by
  refine Shape.unclipped (b:=b) (Fan.bound ..) ?_
  unfold A hi at ha
  linarith only [ha,Fan.depth_pos (Y s r),(abs_le.mp (Shape.depth_error b (Shape.y_size s hr))).1]

theorem A_tile' (hr : r ∈ Icc (1/10^6:ℝ) 6) (ha : A j b s r ≤ hi j) (b' : Bool) :
    tile j (V s r) (X j b' s r) :=
  ⟨(A_tile hr ha).1,(A_tile hr ha).2.1,Fan.bound ..⟩

end
end Annular77

/-! # The annular height band lies between the two endpoint radii -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {w u y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

lemma top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := by
  by_contra! ha
  have hr : 6 ∈ rr := by norm_num
  have ht := A_tile hr ha
  have hv := tile_strip ht
  have hy : 5 ≤ |Y s 6| := by
    unfold V w0 M at hv
    unfold Y
    by_contra! hn
    rw [abs_lt] at hn
    nlinarith only [hv.1,hv.2,hn.1,hn.2,Real.sin_sq_add_cos_sq s]
  have he := (Fan.outside (le_trans (by norm_num) hy)).1
  have hh := pow_le_pow_left₀ (show (0:ℝ)≤4 by norm_num) (show 4 ≤ |Y s 6|-1 by linarith only [hy]) 3
  have hp := (abs_le.mp (depth_error b (y_size s hr))).1
  have hq := B_floor (j:=j) (b:=b) (w:=V s 6) ht.2.2
  unfold A hi at ha
  linarith only [ha,hq,hp,he,hh]

lemma start_B (hw : w ∈ Icc (10/1000:ℝ) (115/10000)) (hu : |u| ≤ 1) :
    B j b w u ≤ 54/10 := by
  have hm : 1/2000 ≤ M-w := by unfold M; linarith only [hw.2]
  have hc : cut ≤ w := by unfold cut; linarith only [hw.1]
  have he : 100/G ≤ 1/2000 := (div_le_iff₀ G_pos).mpr (by linarith only [G_ge 6 (by decide)])
  have ht : tile j w u := ⟨by linarith only [he,hw.1],he.trans hm,hu⟩
  have hx := tile_strip ht
  have hk : 3/10^6 ≤ k j w u := by
    rw [Coords.k_factored hx hc]
    have hq := hm.trans (le_mul_of_one_le_right (sub_nonneg.mpr hx.2)
      (Coords.coeff_bounds (j:=j) (u:=u) hx hc).1)
    linarith only [mul_le_mul hq (Coords.J_bounds (j:=j) (u:=u) hx).1 (by norm_num)
      (le_trans (by norm_num) hq)]
  have hp := le_of_abs_le (Coords.perturbation (j:=j) (b:=b) hx hu)
  have h₁ : 1/(2*G) ≤ 1/10^6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [G_ge 6 (by decide)])
  have h₂ : 1/10^30 ≤ K j b w u := by unfold K; linarith only [hk,hp,h₁]
  have hz := mid_band (hc.trans (Coords.Z_strip (j:=j) (u:=u) hx).1) h₂
  have hl := (abs_le.mp (Coords.regular (j:=j) (b:=b) hx hu)).1
  rw [max_eq_right (Coords.inside (b:=b) ht).2.2.le] at hl
  rw [Coords.B_eq ht]
  linarith only [hl,hz]

local notation "r₀" => (1/10^6:ℝ)

lemma bottom (j b : Bool) (s : ℝ) : A j b s r₀ < 552/100 := by
  have hv : V s r₀ ∈ Icc (10/1000:ℝ) (115/10000) := by
    have h := abs_le.mp (Real.abs_cos_le_one s)
    unfold V w0
    constructor <;> linarith only [h.1,h.2]
  have hy : |Y s r₀| ≤ 1 := by
    rw [Y,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<r₀)]
    linarith only [Real.abs_sin_le_one s]
  have hb := start_B (j:=j) (b:=b) (u:=X j b s r₀) hv (Fan.bound ..)
  have hd := le_of_abs_le (depth_error b (hy.trans (by norm_num)))
  unfold A
  linarith only [hb,hd,(Fan.middle hy).1]

end Shape
end
end Annular77

/-! # Transfer of radial growth to the actual annular charts -/

namespace Annular77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
namespace Shape
variable {j b : Bool} {v y s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

structure Control : Prop where
  val : ∀ j, Val j (B j) (G^20)
  fst : ∀ j, Val j (fun b => d1 (B j b)) (G^20)
  snd : ∀ j, Val j (fun b => d2 (B j b)) (G^20)

lemma coord_pair {f : FN} (h : Val j f (G^20)) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    PairBound tiny (G^22) (f true (V s r) (X j true s r)) (f false (V s r) (X j false s r)) := by
  have hp := h.pair true false (A_tile' hr ha true) (A_tile' hr ha false)
  have he : tiny+|V s r-V s r|+|X j true s r-X j false s r| ≤ G^2*tiny := by
    rw [sub_self,abs_zero,add_zero]
    have hl := (Xpair j s hr).close
    have hu := mul_le_mul_of_nonneg_right (show 1+G ≤ G^2 by nlinarith only [G_ten]) tiny_pos.le
    linarith only [hl,hu]
  refine ⟨hp.left.trans (G_mono (by decide)),hp.right.trans (G_mono (by decide)),hp.close.trans ?_⟩
  calc
    _ ≤ G^20*(G^2*tiny) := mul_le_mul_of_nonneg_left he (pow_nonneg G_pos.le _)
    _ = G^22*tiny := by ring

lemma absorption : 2*G^22*1 + 2*G^22*(2*G) + 2*G*1 ≤ G^25 := by
  have hl : G ≤ G^23 := by simpa only [pow_one] using G_mono (m:=1) (n:=23) (by decide)
  have hh : G^22 ≤ G^23 := G_mono (by decide)
  have hi : 10*G^23 ≤ G^25 := (G_step G_ten 23).trans (G_mono (by decide))
  linarith only [hl,hh,hi,G_pos]

theorem Control.value (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r-A j false s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.val j) hr ha
  have h₂ := Fan.pairDepth (y_size s hr)
  have he : G^22+G ≤ G^25 := by linarith only [absorption,pow_pos G_pos 23,pow_pos G_pos 22,G_pos]
  exact ((h₁.add h₂).mono tiny_pos.le he).close

theorem Control.slope (h : Control) (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r-d2 (A j false) s r| ≤ G^25*tiny := by
  have h₁ := coord_pair (h.fst j) hr ha
  have h₂ := coord_pair (h.snd j) hr ha
  have h₃ := Fan.pairDepthY (y_size s hr)
  have hc := Cap75.PairBound.equal tiny_pos.le (show |-Real.cos s| ≤ 1 by rw [abs_neg];exact Real.abs_cos_le_one _)
  have hs := Cap75.PairBound.equal tiny_pos.le (Real.abs_sin_le_one s)
  have hu := Xrpair j s hr
  rw [A_r_of_tile (A_tile' hr ha true),A_r_of_tile (A_tile' hr ha false)]
  exact ((((h₁.mul hc).add (h₂.mul hu)).add (h₃.mul hs)).mono tiny_pos.le absorption).close

lemma minute : G^25*tiny ≤ 1/10^8 := by
  have h := suppressed (m:=25) (n:=1) (by decide)
  rw [pow_one] at h
  exact h.trans (one_div_le_one_div_of_le (by norm_num) (G_ge 8 (by decide)))

theorem Control.lower (h : Control) (hr : r ∈ rr) (ha : A j b s r ∈ Icc (552/100:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := by
  have hf : 55/10 ≤ A j false s r := by
    cases b
    · linarith only [ha.1]
    · linarith only [ha.1,le_of_abs_le (h.value hr ha.2),minute]
  have g := grow (A_tile' hr ha.2 false) hf
  have hq : 2/10^7 ≤ d2 (A j false) s r := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ r by linarith only [hr.1])
    linarith only [hh,hf,g,hr.2]
  cases b
  · linarith only [hq]
  · linarith only [hq,(abs_le.mp (h.slope hr ha.2)).1,minute]

theorem Control.est (h : Control) : Est where
  continuous j b := Polar.continuous (Energy.continuous j b)
  smooth ht := Polar.smooth (Energy.smooth ht)
  A_tile hr ha := Annular77.A_tile hr ha
  A_tile' hr ha b' := Annular77.A_tile' hr ha b'
  A_lower hr ha := h.lower hr ha
  A_close hr ha := h.value hr ha
  A_deriv_close hr ha := h.slope hr ha
  A_top := top
  A_bottom := bottom

end Shape

end
end Annular77

/-! # The annular angular charts on the regular band -/
namespace Annular77
noncomputable section
open Set
set_option autoImplicit false

theorem shape_control : Shape.Control where
  val := Energy.ctrl0
  fst j := (Energy.ctrl1 j).val
  snd j := (Energy.ctrl2 j).val

theorem shape_est : Shape.Est := shape_control.est

variable {j b : Bool} {s r : ℝ}
local notation "rr" => Icc (1/10^6:ℝ) 6

theorem A_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |A j true s r - A j false s r| ≤ G^25*tiny := shape_est.A_close hr ha

theorem A_deriv_close (hr : r ∈ rr) (ha : A j b s r ≤ hi j) :
    |d2 (A j true) s r - d2 (A j false) s r| ≤ G^25*tiny := shape_est.A_deriv_close hr ha

theorem A_lower (hr : r ∈ rr) (ha : A j b s r ∈ Icc (552/100:ℝ) (hi j)) :
    1/10^7 ≤ d2 (A j b) s r := shape_est.A_lower hr ha

theorem A_bottom (j b : Bool) (s : ℝ) : A j b s (1/10^6) < 552/100 := shape_est.A_bottom j b s

theorem A_top (j b : Bool) (s : ℝ) : hi j < A j b s 6 := shape_est.A_top j b s

end
end Annular77

/-! # The inverse radius on either annular component -/
namespace Annular77
noncomputable section
open Real Function Set
set_option autoImplicit false
variable {j b : Bool} {s r h h' : ℝ}
local notation "J" => Icc (1/10^6:ℝ) 6
local notation "H" => Ioo (554/100:ℝ) (hi j)

theorem A_smooth (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    ContDiffAt ℝ 2 (uncurry (A j b)) (s,r) :=
  shape_est.A_smooth hr ha

theorem A_r (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d2 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(-cos s) +
      d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*sin s :=
  A_r_of_tile (shape_est.A_tile hr ha)

theorem A_s (hr : r ∈ J) (ha : A j b s r ≤ hi j) :
    d1 (A j b) s r = d1 (B j b) (V s r) (X j b s r)*(r*sin s) +
      d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*cos s) :=
  A_s_of_tile (shape_est.A_tile hr ha)

theorem R_mem (hh : h ∈ H) : R j b s h ∈ Ioo (1/10^6:ℝ) 6 :=
  shape_est.R_mem hh

theorem A_R (hh : h ∈ H) : A j b s (R j b s h) = h :=
  shape_est.A_R hh

theorem R_unique (hh : h ∈ H) (hr : r ∈ J) (he : A j b s r = h) : R j b s h = r :=
  shape_est.R_unique hh hr he

theorem R_smooth (hh : h ∈ H) : ContDiffAt ℝ 1 (uncurry (R j b)) (s,h) :=
  shape_est.R_smooth hh

theorem R_along {h : ℝ → ℝ} (hh : h s ∈ H) (hd : HasDerivAt h h' s) :
    HasDerivAt (fun x => R j b x (h x))
      ((h'-d1 (A j b) s (R j b s (h s))) / d2 (A j b) s (R j b s (h s))) s :=
  shape_est.R_along hh hd

theorem R_s (hh : h ∈ H) :
    HasDerivAt (fun x => R j b x h) (-d1 (A j b) s (R j b s h) / d2 (A j b) s (R j b s h)) s :=
  shape_est.R_s hh

theorem R_h (hh : h ∈ H) : HasDerivAt (R j b s) (d2 (A j b) s (R j b s h))⁻¹ h :=
  shape_est.R_h hh

theorem R_tile' (hh : h ∈ H) (b' : Bool) : tile j (V s (R j b s h)) (X j b' s (R j b s h)) :=
  shape_est.R_tile' hh b'

theorem R_tile (hh : h ∈ H) : tile j (V s (R j b s h)) (X j b s (R j b s h)) :=
  shape_est.R_tile hh

theorem R_lower (hh : h ∈ H) : 1/10^7 ≤ d2 (A j b) s (R j b s h) :=
  shape_est.R_lower hh

theorem R_A_smooth (hh : h ∈ H) : ContDiffAt ℝ 2 (uncurry (A j b)) (s,R j b s h) :=
  shape_est.R_A_smooth hh

theorem R_lip (hh : h ∈ H) (hh' : h' ∈ H) :
    |R j b s h - R j b s h'| ≤ 10^7 * |h-h'| :=
  shape_est.R_lip hh hh'

theorem R_close (hh : h ∈ H) (hh' : h' ∈ H) (hd : |h-h'| ≤ tiny) :
    |R j true s h - R j false s h'| ≤ G^26*tiny :=
  shape_est.R_close hh hh' hd

local notation "ρ" => R j b s h
theorem R_A_r (hh : h ∈ H) :
    d2 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*(-cos s) +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xr j b s ρ + depthY b (Y s ρ)*sin s :=
  A_r_of_tile (R_tile hh)

theorem R_A_s (hh : h ∈ H) :
    d1 (A j b) s ρ = d1 (B j b) (V s ρ) (X j b s ρ)*(ρ*sin s) +
      d2 (B j b) (V s ρ) (X j b s ρ)*Xs j b s ρ + depthY b (Y s ρ)*(ρ*cos s) :=
  A_s_of_tile (R_tile hh)

end
end Annular77

namespace Annular77
noncomputable section
open Set Real

theorem H_false {j : Bool} {h : ℝ} (hh : h ∈ Ioo (554/100:ℝ) (hi j)) (s : ℝ) :
    H j false s h = -(rad j false s (R j false s h) * d1 (R j false) s h + ang j false s (R j false s h)) := by
  have hr := R_lower (j:=j) (b := false) (s := s) hh
  have hn : d2 (A j false) s (R j false s h) ≠ 0 := by linarith
  have hd := (R_s (j:=j) (b := false) (s := s) hh).deriv
  change d1 (R j false) s h = _ at hd
  rw [hd]
  unfold H Num Denom
  rw [show rate false = 0 from rfl,zero_mul,add_zero]
  field_simp
  ring

end
end Annular77
