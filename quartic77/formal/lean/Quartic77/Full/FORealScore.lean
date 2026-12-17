import Quartic77.Full.FORealAmp
import Quartic77.Full.FORealPole
import Quartic77.Full.FORealNum

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
variable {κ t i w : ℝ} {v u vd ud A A' Ad Ad' Fd : ℝ → ℝ} {k : Label}

lemma Reach.score (r : Reach κ t i w v u) (l : Match κ 6 vd ud w)
    (ha : Match κ (2*10^6) A A' w) (hd : Match κ (2*10^6) Ad Ad' w)
    (hf : Match κ (10^6) Fd Fd w) (hv : k.Valid) (hw : w ∈ dom) :
    Match κ (10^24)
      (fun z => coeff.score t i (v z) (vd z) (A z) (Ad z) (k.b z) z (k.V z) (k.ρ z) (k.β z) (Fd z))
      (fun z => coeff.score t i (u z) (ud z) (A' z) (Ad' z) (k.b z) z (k.V z) (k.ρ z) (k.β z) (Fd z)) w := by
  have he := r.radius.nonneg
  have hb := Match.equal he (hv.b_smooth.differentiable (by norm_num) w) (hv.b_size w hw)
  have hV := Match.equal he (hv.V_smooth.differentiable (by norm_num) w)
    ((hv.V_size w hw).mono (show 1/10^300 ≤ (1:ℝ) by norm_num))
  have hρ := Match.equal he (hv.ρ_smooth.differentiable (by norm_num) w)
    ((hv.ρ_size w hw).mono (show 1/10^15 ≤ (1:ℝ) by norm_num))
  obtain ⟨hd₁,hv₁⟩ := hv.left hw r.x
  obtain ⟨hd₂,hv₂⟩ := hv.right hw r.x
  have hp := Match.equal he hd₁.diff hv₁
  have hq := Match.equal he hd₂.diff hv₂
  have hi : |i| ≤ 1 := (abs_of_nonneg r.y.1).le.trans r.y.2
  have hw' : Match κ 1 (fun z => z) (fun z => z) w :=
    Match.equal he (hasDerivAt_id' w).differentiableAt ⟨(abs_of_pos (dom_pos hw)).le.trans hw.2,by simp⟩
  have h₁ := (((hw'.scale hi).mul hV).mul hρ).mul (hp.add hq)
  have h₂ := ((r.qm.mul r.km.sq).mul r.dm).mul (((hp.mul hq).mul hf).add h₁)
  have h₃ := (r.dm.scale two_abs).mul (r.common l ha hd)
  have h₄ := ((r.km.scale two_abs).mul (r.ydm l)).mul (r.pole ha hb)
  exact (h₂.sub (((h₃.add h₄).mul hp).mul hq)).mono (by norm_num)

variable {T : Tree} {P : Box} {j : ℝ}

def exactScore (P : Box) (k : Label) (j w : ℝ) :=
  coeff.score (P.t j) P.i (trueLam P j w) (trueLd P j w) (trueA P j w) (trueAd P j w)
    (k.b w) w (k.V w) (k.ρ w) (k.β w) (d1 P.F j w)

lemma Valid.score_size (h : Valid T k) (hr : Rooted T) (hp : T.Has P) (hj : j∈span) (hw : w∈dom) :
    Size (1/10^483) (exactScore P k j) w := by
  have hs : (1:ℝ)/10^508 ≤ 1 := by norm_num
  have hl : (1:ℝ)/10^535 ≤ 1/10^508 := by norm_num
  have hv := h.panel P hp
  have hw' := H_strip hw
  have r := h.reach hr hp hj hw hl hs
  have l := h.slope hr hp hj hw hl hs
  have hu : (10:ℝ)^6+1 ≤ 2*10^6 := by norm_num
  have ha := (Match.of_close (diffW hv.A_smooth) (trueA_diff P j hw') (hv.A_size j hj w hw)
    (h.a_close hr hw hp hj) hs).mono hu
  have hd := (Match.of_close (diffD hv.A_smooth) (gauge_dot P j hw') (hv.Ad_size j hj w hw)
    ((h.ad_close hr hp hj hw).mono (by norm_num)) hs).mono hu
  have hf := Match.equal r.radius.nonneg (diffD hv.F_smooth) (hv.Fd_size j hj w hw)
  exact ((r.score l ha hd hf h.label hw).close.size (hv.score j hj w hw)).mono (by norm_num [tol])

end CertReal

end
end Full77
