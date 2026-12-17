import Quartic75.Exterior.ARRoot
import Quartic75.Low.LOMidSize

/-!
# The inner branch of the annular contour

The reference density works on both sides of the ellipse. On the
outside the mean-value factor exceeds one. Bernoulli's inequality
for the reciprocal bounds this small amplification.
-/
namespace RingChord
noncomputable section
open Quartic75 Set
open LowChord (B_eq C_pos P_der P_cont powers₂)
open LowChord.Mid (density density_size density_dist)
set_option autoImplicit false
local notation "m" => Chart.m
variable {i : Bool} {F s : ℝ}

namespace Mean
local notation "z" => Z true i F s
local notation "v" => B i s
local notation "kk" => k true i F s

theorem gap (h : Root true i F s z) : v-z = kk/C i := by
  rw [B_eq,← h.eqn]
  unfold k
  field_simp [(C_pos i).ne']
  ring

theorem bounds (h : Root true i F s z) (hk : kk < 1/10^30) :
    z < v ∧ v-z ≤ 1/10^30 := by
  have hp : 0 < kk := kAt_pos _ _
  have he := gap h
  have hu := div_le_self hp.le (C_bounds i).1
  exact ⟨sub_pos.mp (he.symm ▸ div_pos hp (C_pos i)),he.trans_le (hu.trans hk.le)⟩

theorem D_mean (h : Root true i F s z) (hk : kk < 1/10^30) :
    ∃ y ∈ Ioo z v, D i F s = (y/z)^m * density i y := by
  have hp : 0 < kk := kAt_pos _ _
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (P i)
    (fun x => x^(m-2:ℝ)*H i x) (bounds h hk).1
    (P_cont i).continuousOn (fun _ hw => P_der i (h.pos.trans hw.1))
  refine ⟨y,hy,?_⟩
  have hy₀ := h.pos.trans hy.1
  rw [eq_div_iff (sub_pos.mpr (bounds h hk).1).ne',gap h] at he
  have hw : z^m*kk=weight F := power _ h.pos
  rw [D,← he,← hw,Real.div_rpow hy₀.le h.pos.le,density,powers₂ hy₀]
  field_simp [hy₀.ne',(C_pos i).ne',hp.ne',(Real.rpow_pos_of_pos h.pos Chart.m).ne']

private theorem factor {x y : ℝ} (hx : 2/100 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ 1/10^30) :
    |(y/x)^m-1| ≤ 1/10^16 := by
  have xp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have yp := xp.trans_le hxy
  have h₁ : 1 ≤ (y/x)^m := Real.one_le_rpow ((one_le_div xp).mpr hxy) Chart.m_pos.le
  have hv : 1-1/10^25 ≤ x/y := (le_div_iff₀ yp).mpr (by linarith only [hx,hxy,hy])
  have he := one_add_mul_self_le_rpow_one_add (s:=-(1/10^25:ℝ)) (by norm_num)
    (show 1 ≤ m by linarith only [Chart.m_bounds.1])
  rw [← sub_eq_add_neg] at he
  have hb := Real.rpow_le_rpow (by norm_num) hv Chart.m_pos.le
  have ht : 1-1/10^20 ≤ (x/y)^m := by linarith only [he,hb,Chart.m_bounds.2]
  have hi : (y/x)^m = ((x/y)^m)⁻¹ := by rw [← Real.inv_rpow (div_pos xp yp).le,inv_div]
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),hi]
  have hu := one_div_le_one_div_of_le (by norm_num) ht
  rw [one_div] at hu
  linarith only [hu]

private theorem approx {x y f : ℝ} (hx : 2/100 ≤ x) (hxy : x ≤ y) (hy : y-x ≤ 1/10^30)
    (hf : |f-1| ≤ 1/10^16) : |f*density i x-density i y| ≤ 1/10000 := by
  have h := LateChord.ArcSize.prod hf (density_size i hx)
  have k := density_dist i (hx.trans hxy) hx
  rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_sub_comm] at k
  rw [show (f-1)*density i x=f*density i x-density i x by ring] at h
  linarith only [h,k,hy,abs_sub_le (f*density i x) (density i x) (density i y)]

theorem D_close (h : Root true i F s z) (hk : kk < 1/10^30) (hz : 2/100 ≤ z) :
    |D i F s-density i v| ≤ 1/10000 := by
  obtain ⟨y,hy,he⟩ := D_mean h hk
  rw [he]
  have hd := (bounds h hk).2
  exact approx (hz.trans hy.1.le) hy.2.le (by linarith only [hd,hy.1])
    (factor hz hy.1.le (by linarith only [hd,hy.2]))

theorem A_close (h : Root true i F s z) (hk : kk < 1/10^30) (hz : 2/100 ≤ z) :
    |A true i F s-density i v| ≤ 1/10000 := by
  have hp : 0 < kk := kAt_pos _ _
  have h₀ : 0 < C i*z-m*kk := h.sign
  have h₁ := mul_le_mul Chart.m_bounds.2.le hk.le hp.le (by norm_num)
  have h₂ := le_mul_of_one_le_left h.pos.le (C_bounds i).1
  let f := C i*z/(C i*z-m*kk)
  have he : A true i F s=f*density i z := by
    unfold A f density
    field_simp [h.pos.ne',h₀.ne',(C_pos i).ne']
  rw [he]
  refine approx hz (bounds h hk).1.le (bounds h hk).2 ?_
  have hl : 1 ≤ f := (one_le_div h₀).mpr (sub_le_self _ (mul_nonneg Chart.m_pos.le hp.le))
  have hu : f ≤ 1+1/10^16 := (div_le_iff₀ h₀).mpr (by linarith only [hz,h₁,h₂])
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]
end Mean
end
end RingChord
