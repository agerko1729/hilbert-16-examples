import Quartic75.Exterior.EANominalWall
import Quartic75.Exterior.ARContact

/-! # Cutting a half-annular circuit into two arcs and two wall intervals -/
namespace Annular75.Nominal.Graph
open Quartic75 Set
noncomputable section
set_option autoImplicit false
local notation "π" => Real.pi
variable {j : Bool} {h s t : ℝ}

private theorem root {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0) :
    ∃ s ∈ Ioo i j, f s = 0 := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hij hf.continuousOn ⟨hj.le,hi.le⟩
  refine ⟨s,⟨?_,?_⟩,he⟩
  · exact lt_of_le_of_ne hs.1 (fun e => hi.ne' (e ▸ he))
  · exact lt_of_le_of_ne hs.2 (fun e => hj.ne (e ▸ he))

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {i j : ℝ}
    (hij : i ≤ j) (hi : 0 < f i) (hj : f j < 0)
    (hu : ∀ s ∈ Ioo i j, ∀ t ∈ Ioo i j, f s = 0 → f t = 0 → s = t) :
    ∃ q ∈ Ioo i j, f q = 0 ∧ (∀ s ∈ Icc i q, 0 ≤ f s) ∧
      ∀ s ∈ Icc q j, f s ≤ 0 := by
  obtain ⟨q,hq,he⟩ := root hf hij hi hj
  refine ⟨q,hq,he,?_,?_⟩
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.1 hi hn
    have hlt := ht.2.trans_le hs.2
    exact hlt.ne (hu t ⟨ht.1,hlt.trans hq.2⟩ q hq het he)
  · intro s hs
    by_contra! hn
    obtain ⟨t,ht,het⟩ := root hf hs.2 hn hj
    have hlt := hs.1.trans_lt ht.1
    exact hlt.ne (hu q hq t ⟨hq.1.trans hlt,ht.2⟩ he het)


variable (G : Graph j h)

private theorem before (hs : s ∈ Icc 0 (π/2)) : s ∈ Icc 0 π :=
  ⟨hs.1,hs.2.trans (by linarith only [Real.pi_pos])⟩
private theorem after (hs : s ∈ Icc (π/2) π) : s ∈ Icc 0 π :=
  ⟨(by positivity : (0:ℝ) ≤ π/2).trans hs.1,hs.2⟩

private theorem before_outer {b : Bool} (hs : s ∈ Icc 0 (π/2)) (hy : G.reach b s ≤ 1) :
    G.Part false (ray b s) := by
  apply G.outer hy
  rw [cos_ray,← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.antitoneOn (before hs) (before ⟨by positivity,le_rfl⟩) hs.2

private theorem after_inner {b : Bool} (hs : s ∈ Icc (π/2) π) (hy : G.reach b s ≤ 1) :
    G.Part true (ray b s) := by
  apply G.inner hy
  rw [cos_ray,← Real.cos_pi_div_two]
  exact Real.strictAntiOn_cos.antitoneOn (before ⟨by positivity,le_rfl⟩) (after hs) hs.1

structure Half (b : Bool) (s t : ℝ) : Prop where
  first : 0 < s
  mid : s < t
  last : t < π
  wall : ∀ v ∈ Icc s t, G.t (ray b v) = -d
  outer : ∀ v ∈ Icc 0 s, G.Part false (ray b v)
  inner : ∀ v ∈ Icc t π, G.Part true (ray b v)
  start : RingChord.Hit false (xor j b) (-h) (G.x (ray b s))
  stop : RingChord.Hit true (xor j b) (-h) (G.x (ray b t))

private theorem half (b : Bool) :
    ∃ s t, G.Half b s t := by
  have hu {inner : Bool} {s t : ℝ} (hs : s ∈ Icc 0 π) (ht : t ∈ Icc 0 π)
      (hy : G.reach b s = 1) (hy' : G.reach b t = 1)
      (hp : G.Part inner (ray b s)) (hq : G.Part inner (ray b t)) : s = t :=
    G.inject hs ht hy hy' ((G.contact hs hy.ge hp).eq.symm.trans (G.contact ht hy'.ge hq).eq)
  obtain ⟨s,hs,hy,hp,hq⟩ := crossing (f:=fun s => 1-G.reach b s)
    (continuous_const.sub (G.reach_cont b)) (show (0:ℝ) ≤ π/2 by positivity)
    (by change 0 < 1 - G.reach b 0; rw [G.reach_zero b Real.sin_zero]; norm_num) (sub_neg.mpr (G.reach_mid b)) (by
      intro x hx y hy h₁ h₂
      have tx := Ioo_subset_Icc_self hx
      have ty := Ioo_subset_Icc_self hy
      rw [sub_eq_zero] at h₁ h₂
      exact hu (before tx) (before ty) h₁.symm h₂.symm (G.before_outer tx h₁.ge) (G.before_outer ty h₂.ge))
  obtain ⟨t,ht,hy',hr,hl⟩ := crossing (f:=fun s => G.reach b s-1)
    ((G.reach_cont b).sub continuous_const) (show π/2 ≤ π by linarith only [Real.pi_pos])
    (sub_pos.mpr (G.reach_mid b)) (by change G.reach b π - 1 < 0; rw [G.reach_zero b Real.sin_pi]; norm_num) (by
      intro x hx y hy h₁ h₂
      have tx := Ioo_subset_Icc_self hx
      have ty := Ioo_subset_Icc_self hy
      rw [sub_eq_zero] at h₁ h₂
      exact hu (after tx) (after ty) h₁ h₂ (G.after_inner tx h₁.le) (G.after_inner ty h₂.le))
  rw [sub_eq_zero] at hy hy'
  have hss := Ioo_subset_Icc_self hs
  have htt := Ioo_subset_Icc_self ht
  refine ⟨s,t,hs.1,hs.2.trans ht.1,ht.2,?_,?_,?_,
    G.contact (before hss) hy.le (G.before_outer hss hy.ge),
    G.contact (after htt) hy'.ge (G.after_inner htt hy'.le)⟩
  · intro v hv
    have hr' : 1 ≤ G.reach b v := by
      rcases le_total v (π/2) with h | h
      · exact sub_nonpos.mp (hq v ⟨hv.1,h⟩)
      · exact sub_nonneg.mp (hr v ⟨h,hv.2⟩)
    exact (G.on_wall ⟨hs.1.le.trans hv.1,hv.2.trans ht.2.le⟩ hr').1
  · exact fun v hv => G.before_outer ⟨hv.1,hv.2.trans hs.2.le⟩ (sub_nonneg.mp (hp v hv))
  · exact fun v hv => G.after_inner ⟨ht.1.le.trans hv.1,hv.2⟩ (sub_nonpos.mp (hl v hv))

structure Slices (s t u v : ℝ) : Prop where
  pos : 0 < s
  st : s < t
  tu : t < u
  uv : u < v
  top : v < 2*π
  left : ∀ x ∈ Icc s t, G.t x = -d
  right : ∀ x ∈ Icc u v, G.t x = -d
  inner : ∀ x ∈ Icc t u, G.Part true x
  outer : ∀ x ∈ Icc v (s+2*π), G.Part false x
  start : RingChord.Hit false (!j) (-h) (G.x s)
  enter : RingChord.Hit true (!j) (-h) (G.x t)
  exit : RingChord.Hit true j (-h) (G.x u)
  stop : RingChord.Hit false j (-h) (G.x v)

theorem part_shift {inner : Bool} (hp : G.Part inner s) : G.Part inner (s+2*π) := by
  have hu : G.curve.u (s+2*π) = G.curve.u s := by simp only [curve,G.x_period,G.t_period]
  have hw : G.curve.w (s+2*π) = G.curve.w s := by simp only [curve,G.x_period,G.t_period]
  refine ⟨?_,?_⟩
  · rw [hu,hw]; exact hp.level
  · rw [Peak75.Nominal.Curve.z,hu,hw]; exact hp.edge

theorem slices :
    ∃ s t u v, G.Slices s t u v := by
  obtain ⟨s,t,L⟩ := G.half true
  obtain ⟨a,b,R⟩ := G.half false
  have pa : xor j true = !j := by cases j <;> rfl
  have pb : xor j false = j := by cases j <;> rfl
  have hp : ∀ z, ray false (2*π-z) = z := fun z => sub_sub_cancel _ _
  refine ⟨s,t,2*π-b,2*π-a,L.first,L.mid,by linarith only [L.last,R.last],
    sub_lt_sub_left R.mid _,sub_lt_self _ R.first,L.wall,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rw [← hp z]
    apply R.wall
    constructor <;> linarith only [hz.1,hz.2]
  · intro z hz
    rcases le_total z π with h | h
    · exact L.inner z ⟨hz.1,h⟩
    rw [← hp z]
    apply R.inner
    constructor <;> linarith only [h,hz.2]
  · intro z hz
    rcases le_total z (2*π) with h | h
    · rw [← hp z]
      apply R.outer
      constructor <;> linarith only [h,hz.1]
    have ht : G.Part false (z-2*π) :=
      L.outer _ ⟨sub_nonneg.mpr h,by linarith only [hz.2]⟩
    simpa only [sub_add_cancel] using G.part_shift ht
  · simpa only [pa,ray,if_true] using L.start
  · simpa only [pa,ray,if_true] using L.stop
  · simpa only [pb,ray,Bool.false_eq_true,if_false] using R.stop
  · simpa only [pb,ray,Bool.false_eq_true,if_false] using R.start

end
end Annular75.Nominal.Graph

