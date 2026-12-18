import Quartic77.Upper.Offset
import Quartic77.Upper.Strip

/-! A simple periodic loop meets a one-way section at most once. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
variable (l : Loop) {a b c s t u : ℝ}

/-- Transverse vector field vertical exactly where requested. -/
def normal (p q : Plane) (t : ℝ) : Plane :=
  (-(l.V t).2 * (dist (l.z t) p * dist (l.z t) q), (l.V t).1)

theorem normal_c (p q : Plane) : Continuous (l.normal p q) := by
  have hz := l.continuous
  have hv := l.cont
  unfold normal;fun_prop

theorem normal_pos {p q : Plane} (ht : l.z t = p ∨ l.z t = q → (l.V t).1 ≠ 0) :
    0 < det (l.V t) (l.normal p q t) := by
  have e : det (l.V t) (l.normal p q t) = (l.V t).1^2 +
      (l.V t).2^2 * (dist (l.z t) p * dist (l.z t) q) := by dsimp [det,normal];ring
  rw [e]
  by_cases h : (l.V t).1 = 0
  · have hn : (l.V t).2 ≠ 0 := fun he => l.nonzero t (Prod.ext h he)
    have h₁ := dist_pos.mpr (fun he => ht (.inl he) h)
    have h₂ := dist_pos.mpr (fun he => ht (.inr he) h)
    positivity
  · positivity

theorem between (h : b < c) (hb : (a,b) ∈ range l.z) (hc : (a,c) ∈ range l.z)
    (good : ∀ t, (l.z t).1 = a → (l.z t).2 ∈ Icc b c → 0 < s*(l.V t).1) : False := by
  have hs : l.strip a b c s 0 := by
    intro t _ hx h₁ h₂
    apply good t (sub_eq_zero.mp (abs_nonpos_iff.mp hx))
    exact ⟨by linarith,by linarith⟩
  obtain ⟨R,hR,hS⟩ := l.widen hs
  have hx : l.z '' Icc 0 l.T = range l.z := by simpa only [zero_add] using l.cover 0
  rw [←hx] at hb hc
  obtain ⟨t,ht,et⟩ := hb
  obtain ⟨u,hu,eu⟩ := hc
  let N := l.normal (a,b) (a,c)
  have hg (i : ℝ) (hi : l.z i = (a,b) ∨ l.z i = (a,c)) : 0 < s*(l.V i).1 := by
    rcases hi with hi|hi
    · exact good i (by rw [hi]) (by rw [hi];exact ⟨le_rfl,h.le⟩)
    · exact good i (by rw [hi]) (by rw [hi];exact ⟨h.le,le_rfl⟩)
  have h₁ := hg t (.inl et)
  have h₂ := hg u (.inr eu)
  have hn : Continuous N := l.normal_c _ _
  have hp (i : ℝ) : 0 < det (l.V i) (N i) :=
    l.normal_pos (fun hi => right_ne_zero_of_mul (hg i hi).ne')
  have hf : Tendsto (fun r : ℝ => -r*s) (𝓝 0) (𝓝 0) := by
    have h' : Continuous (fun r : ℝ => -r*s) := by fun_prop
    simpa only [neg_zero,zero_mul] using h'.tendsto 0
  have small (j k : ℝ) (hk : 0 < k) : ∀ᶠ r in 𝓝 (0:ℝ), r*j < k := by
    exact (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using hk)
  have he := (hf.eventually (l.offset hn hp)).and
    ((small (s*(l.V t).1) (R/2) (half_pos hR)).and (small (s*(l.V u).1) (c-b) (sub_pos.mpr h)))
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hh,hb,hc⟩ := (hh.and
    (he.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
  let B := b-r*(s*(l.V t).1)
  let C := c-r*(s*(l.V u).1)
  have low : b-R/2 < B := by unfold B;linarith only [hb]
  have mid : B < b := sub_lt_self b (mul_pos hr h₁)
  have mid' : b < C := by unfold C;linarith only [hc]
  have high : C < c := sub_lt_self c (mul_pos hr h₂)
  let P := l.move N (-r*s)
  have hcP : Continuous P := l.continuous.add (continuous_const.smul hn)
  have ho (j : ℝ) (hj : j ∈ Icc 0 l.T) : P j ∉ range l.z :=
    hh j hj (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hr)) (left_ne_zero_of_mul h₁.ne'))
  have e₁ : P t = (a,B) := by
    apply Prod.ext <;> dsimp [P,move,N,normal,B] <;> rw [et] <;> simp
    ring
  have e₂ : P u = (a,C) := by
    apply Prod.ext <;> dsimp [P,move,N,normal,C] <;> rw [eu] <;> simp
    ring
  obtain ⟨x,hx⟩ := l.safe_of (e₁ ▸ ho t ht)
  obtain ⟨y,hy⟩ := l.safe_of (e₂ ▸ ho u hu)
  have gh : ∃ w : ℝ, 0 < w ∧ w ≤ x ∧ w ≤ y ∧ w ≤ R/2 ∧ w ≤ b-B ∧ w ≤ C-b := by
    have hh : 0 < min x (min y (min (R/2) (min (b-B) (C-b)))) := by
      simp only [lt_min_iff];exact ⟨hx.1,hy.1,half_pos hR,sub_pos.mpr mid,sub_pos.mpr mid'⟩
    refine ⟨_,hh,?_⟩
    simp only [←le_min_iff,le_refl]
  obtain ⟨w,hw,hx',hy',hR',hm,hm'⟩ := gh
  have sa : l.Safe (a,B) w := l.safe_down hx hw (by simpa using hx')
  have sb : l.Safe (a,C) w := l.safe_down hy hw (by simpa using hy')
  have ss : l.strip a B C s w := by
    intro j hj hy hlow hhigh
    exact hS j hj (hy.trans (by linarith only [hR',hR]))
      (by linarith only [hlow,low,hR']) (by linarith only [hhigh,high,hR',hR])
  have hi := l.index_ne sa sb ss ht (show (l.z t).1 = a by rw [et])
    (show B+w ≤ (l.z t).2 by rw [et]; exact le_sub_iff_add_le'.mp hm)
    (show (l.z t).2 ≤ C-w by rw [et];change b ≤ C-w;linarith only [hm'])
  apply hi
  rw [←e₁,←e₂]
  exact l.constant_index hcP ho ht hu

theorem section_unique {J : Set ℝ} (hi : J.OrdConnected) (hb : b ∈ J) (hc : c ∈ J)
    (pb : (a,b) ∈ range l.z) (pc : (a,c) ∈ range l.z)
    (hs : ∀ t, (l.z t).1 = a → (l.z t).2 ∈ J → 0 < s*(l.V t).1) : b = c := by
  rcases lt_trichotomy b c with he|he|he
  · exact (l.between he pb pc (fun t ht hj => hs t ht (hi.out hb hc hj))).elim
  · exact he
  · exact (l.between he pc pb (fun t ht hj => hs t ht (hi.out hc hb hj))).elim
end Loop

end
end Quartic77.Upper
