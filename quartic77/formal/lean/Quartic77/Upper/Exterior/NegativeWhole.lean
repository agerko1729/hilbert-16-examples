import Quartic77.Upper.Exterior.RayCapture
import Quartic77.Upper.Exterior.WallZones
import Quartic77.Upper.Detect.Trace
import Quartic77.Upper.Detect.TurnNear

/-!
# The reflected whole oval cannot avoid the negative wall

Compare a single wall point at a higher height with the two
axis crossings of the loop. Between them the loop attains the
same radius on its negative U half. A smaller absolute ellipse
value there forces the point strictly above the projective wall.
-/
namespace Quartic77.Upper.Detect
open Fixed Quartic75.Dynamics Set
open Lower77.Wall (ok)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
variable {Γ : Set Plane} {l : ChartLoop Γ} {F s t : ℝ} {k : Bool}
local notation "d" => (Data.d:ℝ)
local notation "δ" => Fixed.Dyadic.ChordForm.delta
local notation "window" => Ioo Peak77.Whole.low Peak77.Whole.high

namespace Witness
def X := Lower77.Wall.pt (-124790)
def height := Fixed.Dyadic.Contact.height X
def z := Q X (-d)
def u := U X (-d)
def w := W X (-d)
theorem mark : X < 0 := by norm_num [X,Lower77.Wall.pt]
theorem valid : ok X ∧ -102865/10^6 < height := by
  have h := (show Lower77.Wall.Test (-124790) (-100809242) (-5732970831)
    (-1028650) (-1028640) by decide +kernel).bound
  push_cast at h
  exact ⟨h.1,by unfold height X;linarith only [h.2.1]⟩
theorem negative : u < 0 ∧ w < 0 := Lower77.signs (Lower77.neg_mark mark valid.1.2)
theorem zp : 0 < z := valid.1.1
theorem kl : -K X (-d) ≤ kAxis z := by
  have h := decomp true X (-d)
  change -K X (-d) = kAxis z-δ*u^2 at h
  linarith only [h,mul_nonneg Fixed.Dyadic.ChordForm.delta_pos.le (sq_nonneg u)]
theorem kp : 0 < kAxis z := (neg_pos.mpr valid.1.2).trans_le kl

theorem high_z : height ≤ high z := by
  have hk : K X (-d) < 0 := valid.1.2
  have h := Real.log_le_log (neg_pos.mpr hk) kl
  rw [Real.log_neg_eq_log] at h
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h Chart.m_pos.le)

theorem higher (hw : F ∈ window) : F+1/10^6 < height := by
  have hl := (Peak77.Ray.upper hw).1
  linarith only [hl,Lower77.Box.F0fit.2,valid.2]

theorem live (hw : F ∈ window) : active F false := by
  have hm := loss (j:=false) valid.1 (by simpa [sign] using mark)
  change height+(X-top false)^2 ≤ maxF false at hm
  have hh : Clear.dec 2000000 ≤ 1/10^6 := by rw [←one_div_pow];exact Clear.dec_le (by decide)
  unfold active
  linarith only [hm,higher hw,hh,sq_nonneg (X-top false)]

end Witness

namespace Trace
variable (p : Trace l F false k) (hw : F ∈ window) (hn : ¬ (p.wall false).run)
  (hs : ∀ t, 𝒲 l t < 0)
include p hw hn hs

private theorem less_raw (hu : 𝒰 l t ≤ 0) : f (l.x t) (l.y t) < Witness.height := by
  have hh := (coords (l.x t) (l.y t)).1
  change l.x t = Peak77.c*𝒰 l t+Peak77.e*𝒲 l t at hh
  have hx : l.x t < 0 := by
    rw [hh]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos Peak77.Coords.c_pos.le hu)
      (mul_neg_of_pos_of_neg Peak77.Coords.e_pos (hs t))
  have ht := p.inert hn (Witness.live hw) (by simpa [sign] using hx)
  have he := (abs_le.mp ((p.route.point t).reg (tiny.trans ht.le))).2
  linarith only [he,Witness.higher hw,Ray.drift_le]

private theorem axis_less (hu : 𝒰 l t=0) :
    0 < (Witness.z-𝒬 l t)*(Z true-𝒬 l t) := by
  have pos := (p.route.point t).toSafe.posQ
  have he := axis_form (show U (l.x t) (l.y t)=0 from hu)
  have hk : 0 < kAxis (𝒬 l t) := he.symm ▸ neg_pos.mpr (p.route.point t).negative
  have hf : high (𝒬 l t)=f (l.x t) (l.y t) := by rw [high,𝒬,he,Real.log_neg_eq_log];rfl
  have h₁ := (p.less_raw hw hn hs hu.le).trans_le Witness.high_z
  rw [←hf] at h₁
  by_contra! hz
  have h := high_tangent Witness.zp (Qmax _ _) pos (Qmax _ _) Witness.kp hk hz
  change (Witness.z-𝒬 l t)^2/4 ≤ 𝒬 l t*(high (𝒬 l t)-high Witness.z) at h
  exact (mul_neg_of_pos_of_neg pos (sub_neg.mpr h₁)).not_ge (le_trans (by positivity) h)

private theorem outer_less (ho : Outer l false t) : 𝒬 l t < Witness.z := by
  have hh := p.axis_less hw hn hs ho.1
  have hx : 𝒬 l t = 1-(𝒰 l t)^2-(𝒲 l t)^2 := rfl
  rw [ho.1] at hx
  have hp : R true < -1*𝒲 l t := ho.2
  have hr : 0 ≤ Z true-𝒬 l t := by nlinarith only [hx,r2 true,hp,(rb true).1]
  exact sub_pos.mp (pos_of_mul_pos_left hh hr)

private theorem inner_more (ho : Inner l false t) : Witness.z < 𝒬 l t := by
  have hh := p.axis_less hw hn hs ho.1
  have hx : 𝒬 l t = 1-(𝒰 l t)^2-(𝒲 l t)^2 := rfl
  rw [ho.1] at hx
  have hp : -1*𝒲 l t < R true := ho.2
  have hr : Z true-𝒬 l t ≤ 0 := by nlinarith only [hx,r2 true,hp,hs t]
  exact sub_neg.mp (neg_of_mul_pos_left hh hr)

private theorem encounter (hr : p.ray.run) : ∃ t, 𝒬 l t=Witness.z ∧ 𝒰 l t ≤ 0 := by
  have hc : Continuous (𝒬 l) := continuous_iff_continuousAt.mpr (fun t => (dq l t).continuousAt)
  rcases classify p.route.toTrack p.face p.ray hr with ⟨hk,h₁,h₂⟩|⟨hk,h₁,h₂⟩
  · have ha := p.outer_less hw hn hs h₁
    have hb := p.inner_more hw hn hs h₂
    have he : 𝒬 l l.T=𝒬 l 0 := by
      have hh : l.z l.T=l.z 0 := by simpa only [zero_add] using l.repeatZ 0
      unfold 𝒬 ChartLoop.x ChartLoop.y
      rw [hh]
    have neg {t : ℝ} (ht : t∈Icc 0 l.T) (hu : t∉Ioo p.ray.a p.ray.b) : 𝒰 l t ≤ 0 := by
      have hv := le_of_not_gt (mt (p.ray.good t ht).mp hu)
      simpa [axisTrigger,←hk,sign] using hv
    rcases le_total Witness.z (𝒬 l 0) with h|h
    · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' p.ray.ha hc.continuousOn ⟨ha.le,h⟩
      exact ⟨t,he,neg ⟨ht.1,ht.2.trans (p.ray.ab.trans p.ray.hb)⟩ (fun ho => ho.1.not_ge ht.2)⟩
    obtain ⟨t,ht,hh⟩ := intermediate_value_Icc' p.ray.hb hc.continuousOn ⟨he.le.trans h,hb.le⟩
    exact ⟨t,hh,neg ⟨p.ray.ha.trans (p.ray.ab.trans ht.1),ht.2⟩ (fun ho => ho.2.not_ge ht.1)⟩
  have hkt : k=true := by cases k <;> simp_all only [ne_eq,not_true_eq_false]
  obtain ⟨t,ht,hh⟩ := intermediate_value_Icc' p.ray.ab hc.continuousOn
    ⟨(p.outer_less hw hn hs h₂).le,(p.inner_more hw hn hs h₁).le⟩
  have he := p.ray.contains hr ht
  exact ⟨t,hh,by simpa [axisTrigger,hkt,sign] using he⟩

private theorem impossible (ht : 𝒬 l t=Witness.z) (hu : 𝒰 l t ≤ 0) : False := by
  have he := p.less_raw hw hn hs hu
  change Real.log (𝒬 l t)+Real.log (K (l.x t) (l.y t))/Chart.m <
    Real.log Witness.z+Real.log (K Witness.X (-d))/Chart.m at he
  rw [ht,add_lt_add_iff_left,div_lt_div_iff_of_pos_right Chart.m_pos,
    ←Real.log_neg_eq_log (K (l.x t) (l.y t)),←Real.log_neg_eq_log (K Witness.X (-d))] at he
  have hk := (Real.log_lt_log_iff (neg_pos.mpr (p.route.point t).negative)
    (neg_pos.mpr (show K Witness.X (-d)<0 from Witness.valid.1.2))).mp he
  have h₁ := decomp true (l.x t) (l.y t)
  have h₂ := decomp true Witness.X (-d)
  change -K (l.x t) (l.y t)=kAxis (𝒬 l t)-δ*(𝒰 l t)^2 at h₁
  change -K Witness.X (-d)=kAxis Witness.z-δ*Witness.u^2 at h₂
  rw [ht] at h₁
  have h₃ : δ*Witness.u^2 < δ*(𝒰 l t)^2 := by linarith only [h₁,h₂,hk]
  have hv := lt_of_mul_lt_mul_left h₃ Fixed.Dyadic.ChordForm.delta_pos.le
  have eq : 1-(𝒰 l t)^2-(𝒲 l t)^2=1-Witness.u^2-Witness.w^2 := ht
  obtain ⟨ha,hb⟩ := Witness.negative
  have h₄ : 𝒰 l t < Witness.u := by nlinarith only [hv,hu,ha]
  have h₅ : Witness.w < 𝒲 l t := by nlinarith only [hv,eq,hb,hs t]
  have h₆ := (coords (l.x t) (l.y t)).2
  have h₇ := (coords Witness.X (-d)).2
  change l.y t= -Peak77.e*𝒰 l t+Peak77.c*𝒲 l t at h₆
  change -d= -Peak77.e*Witness.u+Peak77.c*Witness.w at h₇
  have hx : 0 < (-1)*(l.y t+d) := p.face t
  linarith only [hx,h₆,h₇,mul_lt_mul_of_pos_left h₄ Peak77.Coords.e_pos,
    mul_lt_mul_of_pos_left h₅ Peak77.Coords.c_pos]

theorem no_negative_whole (hr : p.ray.run) : False := by
  obtain ⟨t,ht,hu⟩ := p.encounter hw hn hs hr
  exact p.impossible hw hn hs ht hu

end Trace
end
end Quartic77.Upper.Detect
