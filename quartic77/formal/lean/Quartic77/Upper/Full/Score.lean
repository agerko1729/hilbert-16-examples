import Quartic77.Upper.Full.Normal
import Quartic77.Upper.Full.Samples

namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 600

structure Couple (k l : Label) (w δ : ℝ) : Prop where
  b : k.b w=l.b w
  V : k.V w=l.V w
  ρ : k.ρ w=l.ρ w
  beta : |k.β w-l.β w| ≤ δ
  shift : |k.β w| ≤ 1
  small : |k.b w| ≤ 10^4
  residue : |w*k.V w*k.ρ w| ≤ 1
  depth : |w*(k.ρ w*k.ρ w)| ≤ 1

variable {P : Box} {T : Tree} {k l : Label} {w t j δ κ : ℝ}

theorem rho_bounds (hw : w∈wide) : 1/10^17 ≤ shifted.ρ w ∧ |shifted.ρ w| ≤ 1 :=
  ⟨Level.lower_at hw Tab.sized.ρlo,(Tab.bound.ρ.real_size hw).val.trans (by norm_num)⟩

theorem V_bounds (hw : w∈wide) : |shifted.V w| ≤ 1 :=
  (Tab.bound.V.real_size hw).val.trans (by norm_num)

theorem coupled (hw : w∈wide) : Couple Tab.label.real shifted w tol := by
  have ha : |Tab.label.real.V w| ≤ 1 := V_bounds hw
  have hb : |Tab.label.real.ρ w| ≤ 1 := (rho_bounds hw).2
  refine ⟨rfl,rfl,rfl,shifted_diff w,?_,?_,?_,?_⟩
  · exact (Level.size_at hw Tab.sized.β₀ Tab.sized.β₁).val.trans (by norm_num)
  · exact (Tab.bound.b.real_size hw).val.trans (by norm_num)
  · exact (ArcSize.prod (ArcSize.prod (Level.wide_abs hw) ha) hb).trans (by norm_num)
  · exact (ArcSize.prod (Level.wide_abs hw) (ArcSize.prod hb hb)).trans (by norm_num)

theorem interior (hw : w∈wide) (hp : 0 < w) : Interior shifted w :=
  ⟨⟨by unfold H a;positivity,H_band hw⟩,hp,(by linarith only [(rho_bounds hw).1]),
    (shifted_size hw).trans_lt (by linarith only [hw.2])⟩

theorem Couple.sides (h : Couple k l w δ) (ht : t∈span) (hd : δ ≤ κ) (hu : κ ≤ 1) :
    Pair κ 100 (k.left t w) (l.left t w) ∧ Pair κ 100 (k.right t w) (l.right t w) := by
  have hβ := pair h.shift (h.beta.trans hd) hu
  have hr : Pair κ 1 (w*(k.ρ w*k.ρ w)) (w*(l.ρ w*l.ρ w)) := by
    rw [←h.ρ];exact Match.const hβ.nonneg h.depth
  have ha : Pair κ 1 t t := Match.const hβ.nonneg (abs_le.mpr ht)
  have hb : Pair κ 1 1 1 := Match.const hβ.nonneg (by norm_num)
  exact ⟨((ha.sub hβ).sq.add hr).mono (by norm_num),
    ((hb.add (hβ.times (abs_le.mpr ht))).sq.add (hr.times (ArcSize.prod (abs_le.mpr ht) (abs_le.mpr ht)))).mono
      (by norm_num)⟩

structure Inputs (P : Box) (j w κ : ℝ) : Prop where
  vd : Pair κ 6 (d1 P.lam j w) (trueLd P j w)
  amp : Pair κ (2*10^6) (P.A j w) (trueA P j w)
  ad : Pair κ (2*10^6) (d1 P.A j w) (trueAd P j w)
  fd : Pair κ (10^6) (d1 P.F j w) (d1 P.F j w)

theorem Checked.inputs (h : Checked T k w δ) (hp : T.Has P) (hj : j∈span)
    (hl : 10^31*δ ≤ κ) (hu : κ ≤ 1) : Inputs P j w κ := by
  have b := h.panel P hp
  have hn := h.nonneg
  exact ⟨(pair (b.ld_size j hj) ((h.slope hp hj).trans (by linarith only [hn,hl])) hu).mono (by norm_num),
    (pair (b.A_size j hj) ((h.amplitude hp hj).trans hl) hu).mono (by norm_num),
    (pair (b.Ad_size j hj) ((h.ad hp hj).trans (by linarith only [hn,hl])) hu).mono (by norm_num),
    Match.const (by linarith only [hl,hn]) (b.Fd_size j hj)⟩

theorem Checked.score (h : Checked T k w δ) (e : Couple k l w δ)
    (hp : T.Has P) (hj : j∈span) : |exactScore P l j w| ≤ 10^59*δ := by
  let κ := 10^31*δ
  have hn : 0 ≤ κ := mul_nonneg (by positivity) h.nonneg
  have hu : κ ≤ 1 := by unfold κ; linarith only [h.tiny]
  have hm := h.inputs hp hj (κ:=κ) le_rfl hu
  have r := h.near hp hj (κ:=κ) (by unfold κ; linarith only [h.nonneg]) hu
  obtain ⟨a,b⟩ := e.sides r.x (κ:=κ) (by unfold κ; linarith only [h.nonneg]) hu
  have hb : Pair κ (10^4) (k.b w) (k.b w) := Match.const hn e.small
  have hv : Pair κ 1 (P.i*w*k.V w*k.ρ w) (P.i*w*l.V w*l.ρ w) := by
    rw [←e.V,←e.ρ,mul_assoc,mul_assoc]
    exact Match.const hn (by
      rw [←mul_assoc w]
      exact (ArcSize.prod (Level.wide_abs r.y) e.residue).trans (by norm_num))
  have h₁ := hv.mul (a.add b)
  have h₂ := ((r.qm.mul r.km.sq).mul r.dm).mul (((a.mul b).mul hm.fd).add h₁)
  have h₃ := (r.dm.scale two_abs).mul (r.common hm.vd hm.amp hm.ad)
  have h₄ := ((r.km.scale two_abs).mul (r.ydm hm.vd)).mul (r.pole hm.amp hb)
  have hh : Pair κ (10^27) (P.score k j w) (exactScore P l j w) := by
    unfold exactScore
    rw [←e.b]
    exact (h₂.sub (((h₃.add h₄).mul a).mul b)).mono (by norm_num)
  have hs : |exactScore P l j w-P.score k j w| ≤ 10^27*(10^31*δ) := by
    rw [abs_sub_comm];exact hh.val.close
  linarith only [hs,(h.panel _ hp).score _ hj,abs_sub_abs_le_abs_sub (exactScore P l j w) (P.score k j w),
    h.nonneg]

end
end Full77.Upper
