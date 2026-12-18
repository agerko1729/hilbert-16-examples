import Quartic77.Upper.Full.BroadMotion

/-! Control of the proposed radius by its squared-energy error. -/
namespace Whole77.Broad
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
variable {h t v : ℝ}
def size (h t v : ℝ) := l h^2*(v^2*rat.J t)
def level (h t v : ℝ) := (energy (rat.C t) (size h t v)-(Chart.T+h))/l h^2
structure Shape (h t v : ℝ) : Prop where
  height : h∈strip
  dir : t∈span
  vlo : 3/10 ≤ v
  vhi : v ≤ 3/2
  safe : size h t v ∈ Icc 0 (84/1000)

theorem target (hh : h∈strip) (ht : t∈span) : Shape h t (m t h) := by
  obtain ⟨a,b⟩ := mbounds hh ht
  refine ⟨hh,ht,a.le,b.le,?_⟩
  have hs := (Radius.spec (rat_good.C_bounds t) (strip_band hh)).1
  rw [size,←zm hh]
  exact ⟨hs.1.le,hs.2.le⟩
theorem shape (hh : h∈strip) (ht : t∈span) (he : |(1+t^2)*v-1| ≤ 1/100) : Shape h t v := by
  have hp : 1 ≤ 1+t^2 := by linarith only [sq_nonneg t]
  have hu : 1+t^2 ≤ 2 := by nlinarith only [ht.1,ht.2]
  have ha := abs_le.mp he
  have hd : 0 ≤ v := by nlinarith only [ha.1,hp]
  have hl := mul_le_mul_of_nonneg_right hp hd
  have hr := mul_le_mul_of_nonneg_right hu hd
  refine ⟨hh,ht,by linarith only [hr,ha.1],by linarith only [hl,ha.2],?_,?_⟩
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (rat_good.pos t).le)
  · have hm : l h^2 ≤ 1 := by have hh' := hcompressed hh;unfold r at hh';linarith only [hh']
    have hf : ((1+t^2)*v)^2 ≤ (101/100)^2 := by nlinarith only [ha.1,ha.2]
    rw [size,rat_J,show l h^2*(v^2*(J0*(1+t^2)^2))=l h^2*J0*((1+t^2)*v)^2 by ring]
    exact (mul_le_mul (mul_le_mul hm J0_bounds.2.le J0_pos.le zero_le_one) hf (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem Qs (h t v : ℝ) : (k h).Q t v=1-size h t v := by
  rw [Coeff.Q,kscale,cJ]
  unfold size Coeff.sq;ring
theorem Ks (h t v : ℝ) : (k h).K t v=1-rat.C t*size h t v := by
  rw [Coeff.K,kscale,cL,Rays.C]
  unfold size Coeff.sq
  field_simp [(rat_good.pos t).ne']
theorem level_eq (h t v : ℝ) :
    level h t v=(Real.log ((k h).Q t v)+Real.log ((k h).K t v)/Chart.m-(Chart.T+h))/l h^2 := by
  rw [Qs,Ks];rfl
theorem native_zero (hh : h∈strip) (t : ℝ) : level h t (m t h)=0 := by
  rw [level,size,←zm hh,(Radius.spec (rat_good.C_bounds t) (strip_band hh)).2,sub_self,zero_div]

namespace Shape
variable (hv : Shape h t v)
include hv

theorem conics : 91/100 < (k h).Q t v ∧ (k h).Q t v ≤ 1 ∧ 7/100 < (k h).K t v ∧ (k h).K t v ≤ 1 := by
  rw [Qs,Ks]
  exact Radius.conics (rat_good.C_bounds t) hv.safe
theorem qpos : 0 < (k h).Q t v := lt_trans (by norm_num) hv.conics.1
theorem kpos : 0 < (k h).K t v := lt_trans (by norm_num) hv.conics.2.2.1
theorem den : 15 ≤ (k h).den t v := by
  rw [Coeff.den,cJ,cL,show (k h).m=Chart.m from rfl]
  have hh := mul_le_mul Chart.m_bounds.1.le (jbounds hv.dir).1 (by norm_num) Chart.m_pos.le
  have hp := mul_le_mul hh hv.conics.2.2.1.le (by norm_num) (mul_pos Chart.m_pos (rat_good.pos t)).le
  linarith only [hp,mul_pos (rat_good.L_pos t) hv.qpos]
theorem ab : 6/100 ≤ (k h).Q t v*(k h).K t v := by
  have ha := mul_le_mul hv.conics.1.le hv.conics.2.2.1.le (by norm_num) hv.qpos.le
  linarith only [ha]
theorem cost : |v-m t h| ≤ 25*|level h t v| := by
  have ht := target hv.height hv.dir
  have hs := rat_good.C_bounds t
  have hc : |size h t v-size h t (m t h)| ≤
      |energy (rat.C t) (size h t v)-energy (rat.C t) (size h t (m t h))| := by
    rcases le_total (size h t v) (size h t (m t h)) with hn|hn
    · rw [abs_of_nonpos (sub_nonpos.mpr hn),neg_sub]
      exact (Radius.change hs ht.safe hv.safe hn).1.trans (le_abs_self _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hn),abs_sub_comm]
      exact (Radius.change hs hv.safe ht.safe hn).1.trans (le_abs_self _)
  have hp := pow_pos (l_pos hv.height) 2
  have hl : 1/25 ≤ (v+m t h)*rat.J t := by
    have hm : 6/10 ≤ v+m t h := by linarith only [hv.vlo,ht.vlo]
    have hj := mul_le_mul hm (jbounds hv.dir).1 (by norm_num) (by linarith only [hm])
    linarith only [hj]
  have hw : energy (rat.C t) (size h t (m t h))=Chart.T+h := by
    rw [size,←zm hv.height];exact (Radius.spec hs (strip_band hv.height)).2
  have hy : energy (rat.C t) (size h t v)-(Chart.T+h)=l h^2*level h t v := by
    rw [level,mul_div_cancel₀ _ hp.ne']
  rw [hw,hy,show size h t v-size h t (m t h)=l h^2*((v+m t h)*rat.J t*(v-m t h)) by unfold size;ring,
    abs_mul,abs_mul,abs_mul (l h^2) (level h t v),abs_of_pos hp,abs_of_nonneg (by linarith only [hl] : 0 ≤ (v+m t h)*rat.J t)] at hc
  have ha := le_of_mul_le_mul_left hc hp
  linarith only [ha,mul_le_mul_of_nonneg_right hl (abs_nonneg (v-m t h))]

end Shape
end
end Whole77.Broad
