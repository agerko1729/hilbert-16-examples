import Quartic77.Upper.Full.PairTerms

/-! Uniform propagation of the three polynomial residuals to the
normalized nominal period. -/
namespace Whole77.Broad
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false

private theorem increased {x y B ε : ℝ} (hg : |x| ≤ B) (he : |x-y| ≤ ε) : |y| ≤ B+ε :=
  by linarith only [hg,he,abs_sub_abs_le_abs_sub y x,abs_sub_comm x y]

def gaugeTrack (h : ℝ) : Trace := ⟨fun t => g t h,fun t => gd t h⟩
def Label.primal (a : Label) (h : ℝ) : Trace := ⟨a.prim h,a.signal h⟩

namespace Track
variable {p : Proposal} {a : Label} {t h κ δ : ℝ} (H : Track p a h δ)
include H

theorem site (ht : t∈span) (hk : 200*δ ≤ κ) : Site h t (p.v.val t) (m t h) κ :=
  relation (H.chart ht) (target H.domain ht) (H.radius_fit ht) hk

theorem velocity (ht : t∈span) : |p.v.speed t-md t h| ≤ 10^9*δ := by
  have hs := H.site ht le_rfl
  have hc := H.est t ht
  have hm := hs.turn (hs.const (hc.velocity.trans (by norm_num : (10:ℝ)≤11)))
  have hh := increased hc.turned hm.close
  have ha : (k h).turn t 1 (m t h) (p.v.speed t)=2*(k h).den t (m t h)*(p.v.speed t-md t h) := by
    have he := turned t H.domain
    unfold Coeff.turn at he ⊢
    linear_combination he
  have hu := hs.hy.den
  rw [ha,abs_mul,abs_of_pos (by linarith only [hu] : 0<2*(k h).den t (m t h))] at hh
  linarith only [hh,H.nn,mul_le_mul_of_nonneg_right hu (abs_nonneg (p.v.speed t-md t h))]

theorem guide (ht : t∈span) : |p.a.speed t-gd t h| ≤ 3*10^16*δ := by
  have hs := H.site ht le_rfl
  have hc := H.est t ht
  have hm := hs.gauge (hs.const (hc.guide.trans (by norm_num : (10:ℝ)^6≤2000000)))
  have hh := increased hc.guided hm.close
  have ha : (k h).gauge t 1 (m t h) (p.a.speed t)=
      2*((k h).Q t (m t h)*(k h).K t (m t h))*(k h).den t (m t h)*(p.a.speed t-gd t h) := by
    have he := guided t H.domain
    unfold Coeff.gauge at he ⊢
    linear_combination he
  have hu : 1 ≤ 2*((k h).Q t (m t h)*(k h).K t (m t h))*(k h).den t (m t h) := by
    linarith only [mul_le_mul hs.hy.ab hs.hy.den (by norm_num) (mul_pos hs.hy.qpos hs.hy.kpos).le]
  rw [ha,abs_mul,abs_of_pos (zero_lt_one.trans_le hu)] at hh
  linarith only [hh,H.nn,le_mul_of_one_le_left (abs_nonneg (p.a.speed t-gd t h)) hu]

theorem gauge (ht : t∈span) : |p.a.val t-g t h| ≤ 10^17*δ := by
  have hh : (gaugeTrack h).All := Trace.global (g_der H.domain)
  have hc := H.a.sub hh
  have hl := hc.drift (fun _ hz => H.guide hz) ht (show (-1:ℝ)∈span by norm_num [span])
  have hr := hc.drift (fun _ hz => H.guide hz) ht (show (1:ℝ)∈span by norm_num [span])
  change |(p.a.val t-g t h)-(p.a.val (-1)-g (-1) h)| ≤ _ at hl
  change |(p.a.val t-g t h)-(p.a.val 1-g 1 h)| ≤ _ at hr
  rw [H.closed,g_end H.domain,abs_le] at hr
  rw [abs_le] at hl ⊢
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,H.nn]

theorem residue (ht : t∈span) (hd : δ ≤ 1/10^20) :
    |a.test h t (m t h) (md t h) (g t h) (gd t h) (p.z.speed t)| ≤ 2*10^31*δ := by
  have hs := H.site ht (show 200*δ ≤ 10^11*δ by linarith only [H.nn])
  have he := H.est t ht
  have hvA {x y : ℝ} (hx : |x| ≤ 10^6) (hy : |x-y| ≤ 10^17*δ) : Pair (10^11*δ) 2000000 x y :=
    ⟨hx.trans (by norm_num),(increased hx hy).trans (by linarith only [hd]),by linarith only [hy,H.nn]⟩
  have pA := hvA he.gauge (H.gauge ht)
  have pd := hvA he.guide ((H.guide ht).trans (by linarith only [H.nn]))
  have hx := H.velocity ht
  have hv : Pair (10^11*δ) 11 (p.v.speed t) (md t h) :=
    ⟨he.velocity.trans (by norm_num),(increased he.velocity hx).trans (by linarith only [hd]),
      by linarith only [hx,H.nn]⟩
  have hh := a.factors H.domain ht
  have hp := hcompressed H.domain
  have hl : |a.left h t| ≤ 10 := by rw [abs_of_nonneg (by linarith only [hh.1,hp])];exact hh.2.1
  have hr : |a.right h t| ≤ 10 := by rw [abs_of_nonneg (by linarith only [hh.2.2.1])];exact hh.2.2.2
  have hz : |a.ρ| ≤ 2 := by rw [abs_of_pos (by linarith only [a.lower])];exact a.upper
  have hk : |r h| ≤ 1 := by rw [abs_of_pos hp];exact (range H.domain).2.2.1.le
  have hh := hs.score (l:=a) hv pA pd (hs.const a.bsize)
    (hs.const (he.score.trans (by norm_num : (10:ℝ)^6 ≤ 1000000)))
    (hs.const a.size) (hs.const hz) (hs.const hk) (hs.const hl) (hs.const hr)
  exact (increased he.tested hh.close).trans (by linarith only [H.nn])

theorem pointwise (ht : t∈span) (hd : δ ≤ r h^12/10^50) :
    |p.z.speed t-a.signal h t| ≤ r h^10/10^11 := by
  have hp := hcompressed H.domain
  have hv := pow_le_one₀ (n:=12) hp.le (range H.domain).2.2.1.le
  have hm := H.residue ht (by linarith only [hd,hv])
  have hr := (a.test_lower H.domain ht (p.z.speed t)).trans hm
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have he := pow_pos hp 12
  linarith only [hr,hd,he]

theorem moment (hd : δ ≤ r h^12/10^50)
    (hf : r h^10/10^9 ≤ p.z.val 1-p.z.val (-1)+a.residue h*Real.pi) :
    l h^2*(r h^10/10^10) ≤ Full77.Scalar.nominal F h := by
  have hh : (a.primal h).All := Trace.global (a.rate H.domain)
  have hc := H.z.sub hh
  have he := hc.drift (fun _ ht => H.pointwise ht hd) (show (1:ℝ)∈span by norm_num [span])
    (show (-1:ℝ)∈span by norm_num [span])
  change |(p.z.val 1-a.prim h 1)-(p.z.val (-1)-a.prim h (-1))| ≤ _ at he
  have hl := a.end_eq H.domain
  have hn : r h^10/10^10 ≤ period h/l h^2 := by
    linarith only [hf,hl,(abs_le.mp he).2,pow_pos (hcompressed H.domain) 10]
  rw [nominal_eq H.domain,mul_comm]
  exact (le_div_iff₀ (pow_pos (l_pos H.domain) _)).mp hn

end Track

structure Verified (h : ℝ) : Prop where
  aux : ∃ (p : Proposal) (a : Label), Track p a h (r h^12/10^50) ∧
    r h^10/10^9 ≤ p.z.val 1-p.z.val (-1)+a.residue h*Real.pi

theorem Verified.positive {h : ℝ} (hc : Verified h) (he : 1/10^22 < h) (hd : scale 1400 < -Chart.T-h) :
    scale 1419 < Full77.Scalar.nominal F h := by
  obtain ⟨p,a,H,ha⟩ := hc.aux
  have hl := (range H.domain).2.2.2
  have hh := he.trans_le (range H.domain).1
  have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10^22) hh.le 10
  have hw : scale 1 ≤ r h^10/10^10 := by
    have hz : scale 1 ≤ 1/10^230 := by
      rw [scale,pow_one]
      exact one_div_le_one_div_of_le (pow_pos (by norm_num) _) (G_ge _ (by decide))
    linarith only [hz,hv]
  calc
    _ ≤ scale 1401 := scale_anti (by decide)
    _ = scale 1400*scale 1 := (scale_prod 1400 1).symm
    _ < l h^2*scale 1 := mul_lt_mul_of_pos_right (hd.trans_le hl) (scale_pos _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans (H.moment le_rfl ha)

end
end Whole77.Broad

namespace Whole77.High
open Quartic77.Fixed Quartic75.Dynamics
variable {Γ : Set Plane} {l : Quartic77.Upper.ChartLoop Γ} {j : ℝ}
theorem complete_of_checks (H : High l j) (check : ∀ h∈strip, 1/10^22 < h → Broad.Verified h) :
    Γ∈Full77.Upper.found := by
  by_contra hv
  obtain ⟨a,b,c⟩ := H.reduction hv
  have hh := (H.safe b.le j).mem
  exact (((check _ hh a).positive a b).not_ge ((le_abs_self _).trans c))
end Whole77.High
