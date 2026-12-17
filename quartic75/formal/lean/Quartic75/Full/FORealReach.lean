import Quartic75.Full.FORealDen
import Quartic75.Full.FORealBound
import Quartic75.Flow.LMForm

namespace Full75
noncomputable section
open Quartic75 Set Function
set_option autoImplicit false

namespace CertReal
open LateChord.ArcSize
structure Reach (κ t i w : ℝ) (v u : ℝ → ℝ) : Prop where
  x : t∈span
  y : i∈wide
  radius : Match κ 3 v u w

theorem m_abs : |coeff.m| ≤ 1000 := m_size
theorem c_abs : |coeff.c| ≤ 1 := Cap75.Geom.cc.trans (by norm_num)
theorem e_abs : |coeff.e| ≤ 1 := Cap75.Geom.ec.trans (by norm_num)
theorem d_abs : |coeff.d| ≤ 1 := by
  change |d| ≤ 1
  rw [abs_le]; constructor <;> linarith only [d_bounds.1,d_bounds.2]
theorem nu_abs : |coeff.nu| ≤ 1 := by
  change |Chart.m⁻¹| ≤ 1
  rw [abs_of_pos (inv_pos.mpr Chart.m_pos),←one_div,div_le_one Chart.m_pos]
  linarith only [Chart.m_bounds.1]

theorem two_abs : |(2:ℝ)| ≤ 2 := by norm_num
theorem five_abs : |(5:ℝ)| ≤ 5 := by norm_num

namespace Reach
variable {κ t i w : ℝ} {v u : ℝ → ℝ} (r : Reach κ t i w v u)
include r

lemma cn {a b : ℝ} (h : |a| ≤ b) : Match κ b (fun _ => a) (fun _ => a) w :=
  Match.const r.radius.nonneg h
lemma one : Match κ 1 (fun _ => 1) (fun _ => 1) w := r.cn (by norm_num)

lemma qm : Match κ 40 (fun z => coeff.Q t (v z)) (fun z => coeff.Q t (u z)) w :=
  (r.one.sub (r.radius.sq.times (J_abs r.x))).mono (by norm_num)
lemma km : Match κ 150 (fun z => coeff.K t (v z)) (fun z => coeff.K t (u z)) w :=
  (r.one.sub (r.radius.sq.times (L_abs r.x))).mono (by norm_num)
lemma denm : Match κ (2*10^5) (fun z => coeff.den t (v z)) (fun z => coeff.den t (u z)) w :=
  ((r.km.scale (prod m_abs (J_abs r.x))).add (r.qm.scale (L_abs r.x))).mono (by norm_num)
lemma um : Match κ 3 (fun z => coeff.U t (v z)) (fun z => coeff.U t (u z)) w :=
  (r.radius.times (B_abs r.x).1).mono (by norm_num)
lemma wm : Match κ 3 (fun z => coeff.W t (v z)) (fun z => coeff.W t (u z)) w :=
  (r.radius.times (B_abs r.x).2).mono (by norm_num)
lemma xm : Match κ 6 (fun z => coeff.X t (v z)) (fun z => coeff.X t (u z)) w :=
  ((r.um.scale c_abs).add (r.wm.scale e_abs)).mono (by norm_num)
lemma ym : Match κ 6 (fun z => coeff.Y t (v z)) (fun z => coeff.Y t (u z)) w :=
  ((r.wm.scale c_abs).sub (r.um.scale e_abs)).mono (by norm_num)
lemma dm : Match κ 150 (fun z => coeff.D t (v z)) (fun z => coeff.D t (u z)) w :=
  ((r.cn (prod d_abs d_abs)).sub r.ym.sq).mono (by norm_num)
lemma osm : Match κ 6000 (fun z => coeff.os t (v z)) (fun z => coeff.os t (u z)) w :=
  (r.qm.mul ((r.wm.scale a2_size).sub (r.um.scale a5_size))).mono (by norm_num)
lemma oum : Match κ (2*10^5) (fun z => coeff.ou t (v z)) (fun z => coeff.ou t (u z)) w := by
  have ha := ((r.cn a3_size).add (r.qm.scale a4_size)).add (r.qm.sq.scale a5_size)
  exact ((r.osm.mul r.um).sub ha).mono (by norm_num)
lemma owm : Match κ (2*10^5) (fun z => coeff.ow t (v z)) (fun z => coeff.ow t (u z)) w := by
  have ha := ((r.cn a0_size).add (r.qm.scale a1_size)).add (r.qm.sq.scale a2_size)
  exact ((r.osm.mul r.wm).add ha).mono (by norm_num)
lemma cm : Match κ (10^11) (fun z => coeff.curl t (v z)) (fun z => coeff.curl t (u z)) w := by
  have hu := ((r.um.scale two_abs).mul (r.km.add (r.qm.scale p_abs))).mul r.owm
  have hv := ((r.wm.scale two_abs).mul (r.km.add (r.qm.scale q_abs))).mul r.oum
  have hw := r.um.mul ((r.cn (prod two_abs a1_size)).add (r.qm.scale (prod five_abs a2_size)))
  have hx := r.wm.mul ((r.cn (prod two_abs a4_size)).add (r.qm.scale (prod five_abs a5_size)))
  exact ((hu.sub hv).sub ((r.qm.mul r.km).mul (hw.add hx))).mono (by norm_num)

lemma gauge {g : ℝ → ℝ} (hg : Match κ (10^6) g g w) :
    Match κ (10^18) (fun z => coeff.gauge t i (v z) (g z))
      (fun z => coeff.gauge t i (u z) (g z)) w := by
  obtain ⟨b,c⟩ := B_abs r.x
  obtain ⟨d,e⟩ := Bd_abs r.x r.y
  have hl := (((r.qm.scale two_abs).mul r.km).mul r.denm).mul hg
  have hr := r.cm.scale (prod m_abs (minus (prod b e) (prod c d)))
  exact (hl.sub hr).mono (by norm_num)
end Reach
end CertReal

end
end Full75
