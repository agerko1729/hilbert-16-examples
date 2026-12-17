import Quartic77.Upper.Full.Focus
import Quartic77.Upper.Full.Clearance

/-! Normalization by the radius in the contact direction. The new
parameter is the missing fraction of its squared radius. -/
namespace Whole77.Broad
open Quartic77.Fixed Set
noncomputable section
set_option autoImplicit false
def span := Icc (-1:ℝ) 1
def l (h : ℝ) := rat.lam 0 h
def r (h : ℝ) := 1-l h^2
def m (t h : ℝ) := rat.lam t h/l h
def md (t h : ℝ) := d1 rat.lam t h/l h
def g (t h : ℝ) := A t h/l h
def gd (t h : ℝ) := rat.cur t h/l h

theorem J_zero : rat.J 0=J0 := by rw [rat_J];ring
theorem ref : energy (rat.C 0) J0=Chart.T := by
  have hr : rat.C 0*J0=p*U0^2+q*W0^2 := by
    rw [Rays.C,J_zero,div_mul_cancel₀ _ J0_pos.ne']
    unfold Rays.L rat
    ring
  change _=Real.log (Aux.Q U0 W0)+Real.log (Aux.K U0 W0)/Chart.m
  unfold energy
  rw [hr,J0,Aux.Q,Aux.K]
  simp only [sub_add_eq_sub_sub]

variable {h : ℝ} (hh : h∈strip)
include hh

theorem l_pos : 0 < l h := rat_good.lam_pos 0 (strip_band hh)
theorem lz : l h^2*J0=z (rat.C 0) h := by
  rw [l,rat_good.lam_sq _ (strip_band hh),J_zero,div_mul_cancel₀ _ J0_pos.ne']

theorem range : h ≤ r h ∧ r h ≤ 20*h ∧ r h < 1 ∧ -Chart.T-h ≤ l h^2 := by
  have hc := rat_good.C_bounds 0
  obtain ⟨⟨ha,hb⟩,he⟩ := Radius.spec hc (strip_band hh)
  have hu : J0∈Icc (0:ℝ) (84/1000) := ⟨J0_pos.le,by linarith only [J0_bounds.2]⟩
  have hv : z (rat.C 0) h ∈Icc 0 (84/1000) := ⟨ha.le,hb.le⟩
  have hd : z (rat.C 0) h ≤ J0 := by
    by_contra! hg
    have hx := Radius.anti hc hu hv hg
    rw [ref,he] at hx
    linarith only [hx,hh.1]
  have hn := (Radius.cost hc hv).2
  rw [he,←lz hh] at hn
  have hs := Radius.change hc hu hv hd
  rw [he,ref,←lz hh] at hs
  have hp : 0 ≤ r h := by
    rw [←lz hh] at hd
    unfold r
    nlinarith only [hd,J0_pos]
  have hl := mul_le_mul_of_nonneg_right J0_bounds.1.le hp
  have hr := mul_le_mul_of_nonneg_right J0_bounds.2.le hp
  have hm := mul_le_mul_of_nonneg_right J0_bounds.2.le (sq_nonneg (l h))
  unfold r at *
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [hl,hr,hs.1,hs.2,hm,hn,hp,pow_pos (l_pos hh) 2]

theorem hcompressed : 0 < r h := hh.1.trans_le (range hh).1
theorem anchor : m 0 h = 1 := div_self (l_pos hh).ne'
theorem mpos (t : ℝ) : 0 < m t h := div_pos (rat_good.lam_pos t (strip_band hh)) (l_pos hh)
theorem normalized (t : ℝ) : l h * m t h=rat.lam t h := by
  rw [m,mul_div_cancel₀ _ (l_pos hh).ne']
theorem zm (t : ℝ) : z (rat.C t) h = l h^2*(m t h^2*rat.J t) := by
  rw [←mul_assoc,←mul_pow,normalized hh t,rat_good.lam_sq _ (strip_band hh),div_mul_cancel₀ _ (rat_good.pos t).ne']

theorem envelope (t : ℝ) : J0/2 ≤ m t h^2*rat.J t ∧ m t h^2*rat.J t ≤ 2*J0 := by
  have hz (i : ℝ) : z (rat.C i) h ≤ -Chart.T-h ∧ -Chart.T-h ≤ 2*z (rat.C i) h := by
    obtain ⟨⟨ha,hb⟩,he⟩ := Radius.spec (rat_good.C_bounds i) (strip_band hh)
    have hf := Radius.cost (rat_good.C_bounds i) ⟨ha.le,hb.le⟩
    rw [he] at hf
    constructor <;> linarith only [hf.1,hf.2]
  have hu := hz t
  have hv := hz 0
  rw [zm hh t] at hu
  rw [←lz hh] at hv
  constructor <;> apply le_of_mul_le_mul_left _ (pow_pos (l_pos hh) 2) <;>
    linarith only [hu.1,hu.2,hv.1,hv.2]

omit hh in
theorem jbounds {t : ℝ} (ht : t∈span) : 8/100 ≤ rat.J t ∧ rat.J t ≤ 33/100 := by
  have h₁ : 1 ≤ (1+t^2)^2 := by nlinarith only [sq_nonneg t,sq_nonneg (t^2)]
  have h₂ : t^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
  have h₃ : (1+t^2)^2 ≤ 4 := by nlinarith only [h₂,sq_nonneg t]
  rw [rat_J]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ J0_pos.le,
    mul_le_mul_of_nonneg_left h₃ J0_pos.le,J0_bounds.1,J0_bounds.2]

theorem mbounds {t : ℝ} (ht : t∈span) : 3/10 < m t h ∧ m t h < 3/2 := by
  obtain ⟨hu,hv⟩ := envelope hh t
  have hl := mul_le_mul_of_nonneg_left (jbounds ht).1 (sq_nonneg (m t h))
  have hr := mul_le_mul_of_nonneg_left (jbounds ht).2 (sq_nonneg (m t h))
  constructor <;> nlinarith only [hl,hr,hu,hv,mpos hh t,J0_bounds.1,J0_bounds.2]

theorem wall (t : ℝ) : r h/100 ≤ d^2-rat.y t h^2 := by
  have hs : h+((rat.x t h-xi)^2+(rat.y t h+d)^2) ≤ rat.y t h+d ∧
      h+((rat.x t h+xi)^2+(rat.y t h-d)^2) ≤ d-rat.y t h := by
    apply Full77.Upper.Clearance.two (rat.x t h) (rat.y t h) _ _ hh.1
    · simp only [Chart.Q,Chart.K,rat.Uid,rat.Wid]; exact rat_good.height t (strip_band hh)
    · simp only [Chart.Q,rat.Uid,rat.Wid]; exact rat_good.Q_pos t (strip_band hh)
    · simp only [Chart.K,rat.Uid,rat.Wid]; exact rat_good.K_pos t (strip_band hh)
  have ha : h ≤ d-|rat.y t h| := by
    rw [le_sub_comm,abs_le]
    constructor <;> nlinarith only [hs.1,hs.2,sq_nonneg (rat.x t h-xi),sq_nonneg (rat.x t h+xi),
      sq_nonneg (rat.y t h+d),sq_nonneg (rat.y t h-d)]
  have hb : 1/4 ≤ d+|rat.y t h| := by linarith only [d_bounds.1,abs_nonneg (rat.y t h)]
  have hz := mul_le_mul ha hb (by norm_num) (hh.1.le.trans ha)
  nlinarith only [hz,(range hh).2.1,sq_abs (rat.y t h),hh.1]

theorem m_der (t : ℝ) : HasDerivAt (fun s => m s h) (md t h) t :=
  (d1_has ((rat_good.lam_smooth t (strip_band hh)).differentiableAt (by norm_num))).div_const _
theorem g_der (t : ℝ) : HasDerivAt (fun s => g s h) (gd t h) t := (A_der t hh).div_const _
theorem g_end : g 1 h = -g (-1) h := by rw [g,g,A_end hh,neg_div]

end
end Whole77.Broad
