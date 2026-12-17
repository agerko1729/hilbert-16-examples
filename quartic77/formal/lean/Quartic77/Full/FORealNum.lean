import Quartic77.Full.FORealReach

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Full77.ArcSize (gamma_size t0_size t1_size t3_size t5_size)
open Cap77.Geom (uU uW)
open Full77.ArcSize (prod)

lemma g_abs : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
lemma corr_abs : |(Data.r0:ℝ)| ≤ 20000 ∧ |(Data.r1:ℝ)| ≤ 20000 ∧ |(Data.r2:ℝ)| ≤ 20000 ∧
    |(Data.s0:ℝ)| ≤ 20000 ∧ |(Data.s1:ℝ)| ≤ 20000 ∧ |(Data.s2:ℝ)| ≤ 20000 := by
  exact_mod_cast Data.correction_sizes
namespace Reach
variable {κ t i w : ℝ} {v u vd ud A A' Ad Ad' b : ℝ → ℝ} (r : Reach κ t i w v u)
include r

lemma sm : Match κ 600 (fun z => coeff.shift t (v z)) (fun z => coeff.shift t (u z)) w :=
  ((r.um.scale uU).add (r.wm.scale uW)).mono (by norm_num)
lemma tm : Match κ (10^8) (fun z => coeff.todd t (v z)) (fun z => coeff.todd t (u z)) w := by
  have h := r.xm.sq
  exact (r.xm.mul ((r.cn t1_size).add (h.mul ((r.cn t3_size).add (h.scale t5_size))))).mono (by norm_num)

lemma pole (ha : Match κ (2*10^6) A A' w) (hb : Match κ (10^4) b b w) :
    Match κ (10^12) (fun z => coeff.pole t (v z) (A z) (b z))
      (fun z => coeff.pole t (u z) (A' z) (b z)) w := by
  have h := r.qm.mul r.km
  have hu := (r.tm.sub (h.mul ha)).scale d_abs
  have hv := r.ym.mul (((r.cn t0_size).add (r.km.scale (prod g_abs m_abs))).sub (h.mul hb))
  exact (hu.sub hv).mono (by norm_num)

variable (l : Match κ 6 vd ud w)
include l

lemma udm : Match κ 12 (fun z => coeff.Ud t i (v z) (vd z))
    (fun z => coeff.Ud t i (u z) (ud z)) w :=
  ((l.times (B_abs r.x).1).add (r.radius.times (Bd_abs r.x r.y).1)).mono (by norm_num)
lemma wdm : Match κ 12 (fun z => coeff.Wd t i (v z) (vd z))
    (fun z => coeff.Wd t i (u z) (ud z)) w :=
  ((l.times (B_abs r.x).2).add (r.radius.times (Bd_abs r.x r.y).2)).mono (by norm_num)
lemma ydm : Match κ 24 (fun z => coeff.Yd t i (v z) (vd z))
    (fun z => coeff.Yd t i (u z) (ud z)) w :=
  (((r.wdm l).scale c_abs).sub ((r.udm l).scale e_abs)).mono (by norm_num)
lemma n0m : Match κ (2*10^7) (fun z => coeff.n0 t i (v z) (vd z))
    (fun z => coeff.n0 t i (u z) (ud z)) w :=
  ((r.oum.mul (r.udm l)).add (r.owm.mul (r.wdm l))).mono (by norm_num)
lemma omm : Match κ (10^10) (fun z => coeff.omega t i (v z) (vd z))
    (fun z => coeff.omega t i (u z) (ud z)) w := by
  obtain ⟨a,b,c,d,e,f⟩ := corr_abs
  have hu := ((r.cn a).add (r.qm.scale b)).add (r.km.scale c)
  have hv := ((r.cn d).add (r.qm.scale e)).add (r.km.scale f)
  exact (((r.wm.mul hu).mul (r.udm l)).add ((r.um.mul hv).mul (r.wdm l))).mono (by norm_num)

lemma common (ha : Match κ (2*10^6) A A' w) (hd : Match κ (2*10^6) Ad Ad' w) :
    Match κ (10^18) (fun z => coeff.common t i (v z) (vd z) (A z) (Ad z))
      (fun z => coeff.common t i (u z) (ud z) (A' z) (Ad' z)) w := by
  have hp := r.km.mul (r.omm l)
  have hq := (((ha.scale gamma_size).mul r.km).sub r.sm).mul (r.n0m l)
  have hu := (((r.qm.mul r.km).mul r.sm).mul hd).times nu_abs
  exact ((hp.add hq).add hu).mono (by norm_num)

end Reach
end CertReal

end
end Full77
