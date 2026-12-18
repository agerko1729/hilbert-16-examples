import Quartic77.Upper.Exterior.WholeMargin
import Quartic77.Upper.Exterior.Capture
import Quartic77.Exterior.PKPairs

/-! # The whole peak period has no further near-zeros

Comparison with the two verified probes excludes all additional zeros
down to arbitrarily small positive axis heights. Above the higher
probe the error margin depends on the distance from the crest.
-/
namespace Peak77.Whole
open Quartic77.Fixed Set
open Quartic77.Fixed.Dyadic.ChordForm (delta delta_pos)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F h x : ℝ}

private theorem ratio_bound : 1 ≤ Real.sqrt (q/delta) ∧ Real.sqrt (q/delta) ≤ 2 := by
  have hd : delta = q-p := rfl
  have he : 1 ≤ q/delta := (le_div_iff₀ delta_pos).mpr (by linarith only [hd,p_bounds.1])
  have hf : q/delta ≤ 4 := (div_le_iff₀ delta_pos).mpr (by linarith only [hd,p_bounds.2,q_bounds.1])
  exact ⟨Real.le_sqrt_of_sq_le (by linarith only [he]),
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hf]⟩⟩

theorem scale_le (hf : F ≤ 0) : scale F ≤ 1 := by
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos Chart.m_pos.le hf)
  apply (div_le_iff₀ (show 0 < 2*Real.sqrt (q/delta) by linarith only [ratio_bound.1])).mpr
  linarith only [he,ratio_bound.1]

theorem scale_ge (hf : -1/2 ≤ F) : D ≤ scale F := by
  have he := D_power (show 1/10 ≤ Real.exp F by linarith only [Real.add_one_le_exp F,hf]) 2789 (by decide)
  rw [←exp_pow] at he
  apply (le_div_iff₀ (show 0 < 2*Real.sqrt (q/delta) by linarith only [ratio_bound.1])).mpr
  linarith only [he,mul_le_mul_of_nonneg_left ratio_bound.2 D_pos.le,D_pos]

theorem F0_gap : height F0 + D ≤ B C := by
  have hp := Coords.q_pos
  have hz : 1/10 ≤ Z v0 l := by linarith only [Zref_bounds.1]
  have hk : 0 < k v0 := by linarith only [kref_bounds.1]
  have he : height F0 = (Z v0 l)^2789*(k v0/q) := by
    unfold height F0
    rw [mul_add,mul_div_cancel₀ _ Chart.m_pos.ne',Real.exp_add,exp_pow,
      Real.exp_log (by linarith only [hz]),Real.exp_log hk]
    ring
  have hv : A-Z v0 l=k v0/q+(1-p/q)*l^2 := by unfold A Z; ring
  have hw : 1/10000 ≤ (1-p/q)*l^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right pq_bounds.1.le (sq_nonneg l),l_bounds.1]
  have hu : Z v0 l ∈ Icc 0 A :=
    ⟨by linarith only [hz],by linarith only [hv,hw,div_pos hk hp]⟩
  refine le_trans ?_ (B_max hu)
  rw [he,B,hv]
  linarith only [mul_le_mul_of_nonneg_left hw (pow_nonneg hu.1 2789),D_power hz 2789 (by decide),D_pos]

def high := F0-PK77.upper.lo 0
def low := F0-PK77.upper.hi 0

private theorem lo_mem : PK77.upper.lo 0 ∈ Scalar.strip true :=
  Scalar.launch_subset (PK77.upper.launch ⟨le_rfl,(PK77.upper.windows 0).2.1.le⟩)
private theorem hi_mem : PK77.upper.hi 0 ∈ Scalar.strip true :=
  Scalar.launch_subset (PK77.upper.launch ⟨(PK77.upper.windows 0).2.1.le,le_rfl⟩)

theorem order : low < high := sub_lt_sub_left (PK77.upper.windows 0).2.1 _

theorem low_bound : -1/2 ≤ low := by
  have hh : PK77.upper.hi 0 < 1/1000 := hi_mem.2
  unfold low
  linarith only [F0_bounds.1,hh]

private theorem unweight {u v : ℝ} (hp : 0 < u) (hu : u ≤ 1) (ht : 1/10^82 < u*v) :
    D ≤ v := by
  have hv : 0 ≤ v :=
    (pos_of_mul_pos_right (lt_trans (by positivity) ht) hp.le).le
  exact ((D_small 82 (by decide)).trans ht.le).trans (mul_le_of_le_one_left hv hu)

local notation "P" => PK77.Cert.Pair0.bracket

theorem high_sign : period (height high) ≤ -D^2 := by
  have he := (P).pos
  change 1/10^82 < 1*(PK77.tau (P).hi*Nominal.test true (PK77.upper.lo 0)) at he
  rw [one_mul] at he
  have hu : PK77.tau (P).hi ≤ 1 := by linarith only [(P).good_hi.scale]
  have hv := unweight (PK77.tau_pos _) hu he
  have ht := mul_le_mul (scale_ge (low_bound.trans order.le)) hv D_pos.le (scale_pos high).le
  have hz : period (height high) = -scale high*Nominal.test true (PK77.upper.lo 0) :=
    period_test lo_mem
  linarith only [hz,ht]

theorem low_sign : D^2 ≤ period (height low) := by
  have he := (P).neg
  change 1*(PK77.tau (P).lo*Nominal.test true (PK77.upper.hi 0)) < -(1/10^82) at he
  have hu : PK77.tau (P).lo ≤ 1 := by linarith only [(P).good_lo.scale]
  have hv : D ≤ -Nominal.test true (PK77.upper.hi 0) :=
    unweight (PK77.tau_pos _) hu (by linarith only [he])
  have ht := mul_le_mul (scale_ge low_bound) hv D_pos.le (scale_pos low).le
  have hz : period (height low) = -scale low*Nominal.test true (PK77.upper.hi 0) :=
    period_test hi_mem
  linarith only [hz,ht]

theorem below (hl : F ≤ low) : D^2 ≤ period (height F) :=
  low_sign.trans (lower (height_pos F) (height_mono hl) ((pow_pos D_pos 2).trans_le low_sign))

theorem above {η : ℝ} (hu : high ≤ F) (hp : 0 < η) (hz : η ≤ 1)
    (hg : height F + η ≤ B C) : period (height F) ≤ -(η^2*D^3) :=
  upper (height_pos high) (height_mono hu) high_sign hp hz hg

theorem trap (hg : height F + D^6 ≤ B C) (hs : |period (height F)| ≤ 1/G) :
    F ∈ Ioo low high := by
  obtain ⟨hl,hr⟩ := abs_le.mp hs
  constructor
  · exact lt_of_not_ge (fun h => ((D_Huge 2 (by decide)).trans_le (below h)).not_ge hr)
  · by_contra! he
    have h := above he (pow_pos D_pos 6) (pow_le_one₀ D_pos.le D_le) hg
    rw [show (D^6)^2*D^3 = D^15 by ring] at h
    linarith only [h,hl,D_Huge 15 (by decide)]

theorem trap_test {a b : ℝ} (hf : F ≤ 0) (hg : height F + D^6 ≤ B C)
    (ht : Nominal.Turns F a b) (hs : |Nominal.upper F a b| ≤ 1/G) : F ∈ Ioo low high := by
  apply trap hg
  rw [period_eq ht,abs_mul,abs_neg,abs_of_pos (scale_pos F)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scale_le hf)).trans hs

theorem exhaustive : PK77.upper.Exhaustive := by
  intro h hh hs
  have hp : 0 < h := by linarith only [hh.1]
  have hz := Nominal.turns_spec (Scalar.launch_subset hh)
  have hd : D^6 ≤ D := by
    simpa only [pow_one] using (pow_le_pow_of_le_one D_pos.le D_le (show 1 ≤ 6 by decide))
  have hg : height (F0-h)+D^6 ≤ B C :=
    (add_le_add (height_mono (sub_le_self F0 hp.le)) hd).trans F0_gap
  obtain ⟨hl,hr⟩ := trap_test (by linarith only [F0_bounds.2,hp]) hg hz hs
  unfold low at hl
  unfold high at hr
  exact ⟨0,by linarith only [hr],by linarith only [hl]⟩

theorem count : (traces true).encard = 1 := traces_encard PK77.upper exhaustive

#print axioms count

end
end Peak77.Whole
