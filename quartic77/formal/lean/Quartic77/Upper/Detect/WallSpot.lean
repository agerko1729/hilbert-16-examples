import Quartic77.Upper.Detect.Eval
import Quartic77.Upper.Detect.Tops

/-! Approximating a cut crossing by the two wall contacts or by the stationary point. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Clear (dec dec_pos dec_le dec_add dec_mul small esmall)
open Full77.Touch (dd cent two_dec)
local notation "m" => Chart.m
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "c" => (Data.c:ℝ)
local notation "e" => (Data.e:ℝ)
local notation "d" => (Data.d:ℝ)

open Lower77.Wall (ok slope tangent)
open Quartic77.Fixed.Dyadic.Contact (height)
variable {x y F l r : ℝ} {j : Bool}

def active (F : ℝ) (j : Bool) := F+dec 2000000 < maxF j

theorem gates (hx : ok x) (hj : 0 < sign j*x) (hy : |y+d| ≤ 1/1000) :
    1/1000 ≤ sign j*U x y ∧ 1/1000 ≤ sign j*W x y := by
  obtain ⟨a,b,h,k⟩ := Chart.rotation_bounds
  have h₁ : 27/100 ≤ -y := by linarith only [(abs_le.mp hy).2,Chart.d_bounds.1]
  have h₂ : -y ≤ 3/10 := by linarith only [(abs_le.mp hy).1,Chart.d_bounds.2]
  have hp : 0 ≤ c := by linarith only [a]
  have hq : 0 ≤ e := by linarith only [h]
  have hy : 0 ≤ -y := by linarith only [h₁]
  change 1/1000 ≤ sign j*(c*x-e*y) ∧ 1/1000 ≤ sign j*(e*x+c*y)
  cases j <;> simp only [sign,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul,neg_pos] at hj ⊢
  · have hr : 123/1000 ≤ -x := by linarith only [Lower77.neg_mark hj hx.2,Low77.ep_left.2]
    constructor
    · linarith only [mul_le_mul a.le hr (by norm_num) hp,mul_le_mul k.le h₂ hy (by norm_num)]
    · linarith only [mul_le_mul h.le hr (by norm_num) hq,mul_nonneg hp hy]
  · have hr : 93/100 ≤ x := by linarith only [Lower77.Wall.pos_mark hj hx.2,Low77.ep_right.1]
    constructor
    · linarith only [mul_le_mul a.le hr (by norm_num) hp,mul_nonneg hq hy]
    · linarith only [mul_le_mul h.le hr (by norm_num) hq,mul_le_mul b.le h₂ hy (by norm_num)]

theorem split_sign {v : ℝ} (hv : v ≠ 0) : ∃ j : Bool, 0 < sign j*v := by
  rcases lt_or_gt_of_ne hv with h|h
  · exact ⟨false,by simpa [sign] using h⟩
  · exact ⟨true,by simpa [sign] using h⟩
theorem sq_clip {n : ℕ} {u : ℝ} (h : u^2 ≤ dec (n*2)) : |u| ≤ dec n := by
  rw [dec_mul,←sq_abs] at h
  exact (sq_le_sq₀ (abs_nonneg _) (dec_pos _).le).mp h

namespace Spot
variable (h : Spot F x y) (hg : |L y| ≤ clip)
include h hg
theorem wf : |f x y-height x| ≤ dec 39000000 :=
  close_f (n:=39000000) (k:=40000000) (by decide) h.area (h.wall hg) (h.wallpair hg)
theorem ok' : ok x := ⟨(h.wall hg).qp,(h.wall hg).kn⟩
theorem weak : F-dec 38000000 ≤ height x := by
  have hi : 2*drift ≤ dec 39000000 := two_dec (by decide)
  linarith only [hi,h.raw,(abs_le.mp (h.wf hg)).2,two_dec (by decide : 38000000+1 ≤ 39000000)]
theorem crossing (hb : eps^2 ≤ |L y|) : |height x-F| ≤ dec 38000000 := by
  have hi : 2*drift ≤ dec 39000000 := two_dec (by decide)
  rw [abs_le]
  constructor
  · linarith only [h.weak hg]
  · linarith only [hi,(abs_le.mp (h.reg hb)).2,(abs_le.mp (h.wf hg)).1,two_dec (by decide : 38000000+1 ≤ 39000000)]
omit h in
theorem tiny_wall : |L y| ≤ 1/1000 := hg.trans ((dec_le (by decide : 3 ≤ 40000000)).trans (by norm_num [dec]))
theorem away : 1/100 ≤ |x| := Clear.xaway h.negative.le (tiny_wall hg)
theorem side : ∃ j : Bool, 0 < sign j*x :=
  split_sign (abs_pos.mp ((by norm_num : (0:ℝ) < 1/100).trans_le (h.away hg)))

theorem full (hj : 0 < sign j*x) : 1/1000 ≤ sign j*U x y ∧ 1/1000 ≤ sign j*W x y :=
  gates (h.ok' hg) hj (tiny_wall hg)
theorem quiet (hj : 0 < sign j*x) (ha : ¬active F j) : |x-top j| ≤ dec 900000 := by
  have hd : maxF j ≤ F+dec 2000000 := le_of_not_gt ha
  apply sq_clip
  linarith only [loss (h.ok' hg) hj,h.weak hg,hd,dec_le (by decide : 2000000 ≤ 38000000),
    two_dec (by decide : 900000*2+1 ≤ 2000000)]

theorem approx (hj : 0 < sign j*x) (hp : ContactsAt j F l r) (hb : eps^2 ≤ |L y|) :
    (x ≤ top j → |x-l| ≤ dec 19000000) ∧ (top j ≤ x → |x-r| ≤ dec 19000000) := by
  have hi := h.crossing hg hb
  constructor
  · intro hx
    have ha := diff_height (h.ok' hg) hp.left hj hp.ls (.inl ⟨hx,hp.ord.1.le⟩)
    rw [hp.fh] at ha
    exact sq_clip (ha.trans hi)
  · intro hx
    have ha := diff_height (h.ok' hg) hp.right hj hp.rs (.inr ⟨hx,hp.ord.2.le⟩)
    rw [hp.gh] at ha
    exact sq_clip (ha.trans hi)
theorem velocity : |Fixed.Aux.alphaX x y-Q x (-d)*K x (-d)*slope x| ≤ dec 39000000 := by
  have ha := (h.wallpair hg).bound Tau.first Pair.keys.2.2.1 true false
  have hd := (h.ok' hg)
  have hn := (Quartic77.Fixed.Dyadic.ChordForm.wall_height_deriv hd.1.ne' hd.2.ne).unique
    (PK77.Move.wall_der hd.1 hd.2)
  have hh : df₀ x (-d) 1 0=slope x := by
    unfold df₀
    rw [show U 1 0=c by simp [U,Fixed.Aux.U],show W 1 0=e by simp [W,Fixed.Aux.W]]
    exact hn
  rw [Tau.first_eq,(h.wall hg).first,hh] at ha
  exact ha.sub.trans (small (by decide))

theorem through (hj : 0 < sign j*x) (ho : active F j) (hb : eps^2 ≤ |L y|) :
    0 < (x-top j)*Fixed.Aux.alphaX x y := by
  have hh := tangent (h.ok' hg) (summit j).point (same hj (summit j).side)
  have hv := (abs_le.mp (h.crossing hg hb)).2
  have ha : dec 2100000 ≤ (top j-x)*slope x := by
    unfold active maxF at ho
    linarith only [hh,ho,hv,sq_nonneg (x-top j),two_dec (by decide : 2000000+1 ≤ 2100000),
      dec_le (by decide : 2100000 ≤ 38000000)]
  have hu : |x-top j| ≤ 10^1 := by
    obtain ⟨hp,hq⟩ := (summit j).fit
    have hg' : -(2:ℝ) ≤ Lower77.Marks.lo j ∧ Lower77.Marks.hi j ≤ 2 := by
      cases j <;> norm_num [Lower77.Marks.lo,Lower77.Marks.hi,Lower77.Marks.lower]
    rw [abs_le];constructor <;> linarith only [hp,hq,hg'.1,hg'.2,(abs_le.mp h.disk.left).1,(abs_le.mp h.disk.left).2]
  have hz : dec 37020 ≤ -(Q x (-d)*K x (-d)) := le_neg.mp (h.wall hg).base
  have hd := mul_le_mul ha hz (dec_pos _).le ((dec_pos _).le.trans ha)
  rw [←dec_add] at hd
  have he := (Cap77.Geom.prod hu (h.velocity hg)).trans (small (n:=2200000) (by decide))
  linarith only [hd,(abs_le.mp he).1,dd (by decide : 2100000+37020 < 2200000)]
end Spot
end Detect

end
end Quartic77.Upper
