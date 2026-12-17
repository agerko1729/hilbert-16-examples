import Quartic75.Exterior.PEShiftBase
import Quartic75.Exterior.PKWallSize
import Quartic75.Exterior.PEBodyBasic

/-! # Lipschitz estimate for the normalized shift on the thin contact interval -/
namespace PeakEarly.Shift
open Quartic75 Set LateChord.ArcSize PKChord.WallSize
open LowChord.Fractions (N N_eq)
open LowChord (load)
open LateChord.WallSize (g_size invm)
noncomputable section
set_option autoImplicit false
variable {t : ℝ}

private theorem u_low (ht : t ∈ Locate.right) : 1/1000 ≤ ue (Q t) := by
  have hm : 799/10000 ≤ 1-Q t := by linarith only [(Locate.qr ht).2]
  have he := mul_le_mul Peak75.q_bounds.1.le hm (by norm_num) Peak75.Coords.q_pos.le
  have hd : 1/10^6 ≤ (q*(1-Q t)-1)/delta := by
    apply (le_div_iff₀ Dyadic.ChordForm.delta_pos).mpr
    linarith only [he,PKChord.delta_range.2]
  unfold ue
  nlinarith only [Real.sqrt_nonneg ((q*(1-Q t)-1)/delta),hd,
    Real.sq_sqrt (le_trans (by norm_num) hd)]

private theorem root_step {g : ℝ → ℝ} {M : ℝ} (hg : Step g t M 100)
    (hl : 1/1000 ≤ Real.sqrt (g t)) (hu : Real.sqrt (g t) ≤ 2) :
    Step (fun t => Real.sqrt (g t)) t 2 (10^5) := by
  have hp : 0 < Real.sqrt (g t) := lt_of_lt_of_le (by norm_num) hl
  obtain ⟨z,hz,h⟩ := hg.der
  have hh : 0 < 2*Real.sqrt (g t) := by positivity
  refine ⟨(abs_of_pos hp).le.trans hu,_,?_,h.sqrt (Real.sqrt_pos.mp hp).ne'⟩
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
  linarith only [hz,hl]

private theorem uw_step (ht : t ∈ Locate.right) :
    Step (fun t => ue (Q t)) t 2 (10^5) ∧ Step (fun t => we (Q t)) t 2 (10^5) := by
  have hu := wall_box ht
  have hz := (qjet hu).step
  have h1 := Step.const (l:=t) (show |(1:ℝ)| ≤ 1 by norm_num)
  have hd := Step.const (l:=t) Body.idelta
  have hq : |q| ≤ 13 := by rw [abs_of_pos Peak75.Coords.q_pos]; linarith only [Peak75.q_bounds.2]
  have hp : |p| ≤ 13 := abs_le.mpr ⟨by linarith only [Chart.p_bounds.1],by linarith only [Chart.p_bounds.2]⟩
  have ha : Step (fun t => (q*(1-Q t)-1)/delta) t 100 100 := by
    simp only [div_eq_mul_inv]
    exact ((((h1.sub hz).scale hq).sub h1).mul hd).mono (by norm_num) (by norm_num)
  have hb : Step (fun t => (1-p+p*Q t)/delta) t 100 100 := by
    simp only [div_eq_mul_inv]
    exact (((h1.sub (Step.const hp)).add (hz.scale hp)).mul hd).mono (by norm_num) (by norm_num)
  have hh := Body.we_lower (z:=Q t) (by linarith only [(Locate.qr ht).1])
  exact ⟨root_step ha (u_low ht) (Body.ue_upper (PKChord.Qp hu).le),
    root_step hb ((by norm_num : (1:ℝ)/1000 ≤ 1/100).trans hh) (Body.we_upper (PKChord.Q_both hu).2)⟩

private theorem Hstep {a b c : ℝ} (ht : t ∈ PKChord.band)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Step (fun t => Dyadic.ChordForm.H a b c (Q t)) t (10^5) (10^5) := by
  have h := (qjet ht).step
  exact (((Step.const (prod m1 ha)).add (h.scale (prod m_size hb))).add
    (h.sq.scale (prod m2 hc))).mono (by norm_num) (by norm_num)

private theorem nstep (ht : t ∈ PKChord.band) : Step N t (10^5) (10^5) := by
  rw [show N = _ from funext N_eq]
  simp only [div_eq_mul_inv,one_mul]
  have h := ((omstep ht).sub ((Tstep ht).mul (Step.const invm))).mul (qjet ht).step
  have h' := ((Tjet ht).step.scale (minus (by norm_num : |(1:ℝ)| ≤ 1) invm)).mul (qstep ht)
  exact (h.sub h').mono (by norm_num) (by norm_num)

theorem ratio_step (ht : t ∈ Locate.right) : Step ratio t (10^10) (10^20) := by
  have h := wall_box ht
  have hq := (qjet h).step
  have hl : Step load t (10^5) (10^5) :=
    ((hq.sq.mul (kstep h)).add ((((qstep h).scale m_size).mul hq).mul (kjet h).step)).mono
      (by norm_num) (by norm_num)
  have hp : 0 < load t := (by norm_num : (0:ℝ)<1/2).trans_le (load_lower ht)
  have hi : |(load t)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hp),←one_div,div_le_iff₀ hp]
    linarith only [load_lower ht]
  obtain ⟨hu,hw⟩ := uw_step ht
  have ha := (Hstep h a0_size a1_size a2_size).mul (hw.add (uwjet h).2.step)
  have hb := (Hstep h a3_size a4_size a5_size).mul (hu.add (uwjet h).1.step)
  have he := ((nstep h).add ((hq.scale g_size).mul (kstep h))).add ((qstep h).mul (ha.sub hb))
  unfold ratio
  simp only [div_eq_mul_inv]
  exact (he.neg.mul (hl.inv hp.ne' hi)).mono (by norm_num) (by norm_num)

theorem close {u v : ℝ} (hu : u ∈ Locate.right) (hv : v ∈ Locate.right) :
    |ratio u-ratio v| ≤ 1/10^65 := by
  have hd : |u-v| ≤ 1/10^85 := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have hh := Step.dist (convex_Icc _ _) (fun _ ht => ratio_step ht) hu hv
  linarith only [hh,hd]

#print axioms close
end
end PeakEarly.Shift
