import Quartic77.Upper.Period
import Quartic77.Upper.Threshold

/-! Testing the direction of the vector field at extremal points of a periodic orbit. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace ChartLoop
variable {Γ : Set Plane} (l : ChartLoop Γ)
open Clear
abbrev x (t : ℝ) := (l.z t).1
abbrev y (t : ℝ) := (l.z t).2
abbrev v (t : ℝ) := Fixed.Aux.alphaX (l.x t) (l.y t)
abbrev u (t : ℝ) := -Fixed.Aux.alphaY (l.x t) (l.y t)
abbrev small := ∀ t, Low (l.x t) (l.y t)

def clock (t s r : ℝ) := t+s*L (l.y t)^2*r
theorem start (t s : ℝ) : l.clock t s 0 = t := by simp [clock]
theorem tick (t s : ℝ) : HasDerivAt (l.clock t s) (s*L (l.y t)^2) 0 := by
  simpa only [mul_one] using ((hasDerivAt_id (0:ℝ)).const_mul (s*L (l.y t)^2)).const_add t
theorem tangent (t s : ℝ) : HasDerivAt (l.z ∘ l.clock t s) (s • flow (l.z t)) 0 := by
  have hh := (l.der (l.clock t s 0)).scomp 0 (l.tick t s)
  rw [l.start,l.speed,smul_smul] at hh
  have hu : s*L (l.y t)^2 * (1/(Fixed.Aux.L (l.z t).2)^2) = s := by
    change s*L (l.y t)^2*(1/L (l.y t)^2)=s
    have h : L (l.y t) ≠ 0 := l.off t
    field_simp
  rwa [hu] at hh
theorem step_x (t s : ℝ) : HasDerivAt (l.x ∘ l.clock t s) (s*l.u t) 0 :=
  first_der (l.tangent t s)
theorem step_y (t s : ℝ) : HasDerivAt (l.y ∘ l.clock t s) (s*l.v t) 0 :=
  second_der (l.tangent t s)
theorem step_q (t s : ℝ) :
    HasDerivAt (fun r => Q (l.x (l.clock t s r)) (l.y (l.clock t s r)))
      (dq (l.x t) (l.y t) (s*l.u t) (s*l.v t)) 0 := by
  simpa only [comp_apply,l.start] using Q_der (l.step_x t s) (l.step_y t s)
theorem step_k (t s : ℝ) :
    HasDerivAt (fun r => K (l.x (l.clock t s r)) (l.y (l.clock t s r)))
      (Clear.dk (l.x t) (l.y t) (s*l.u t) (s*l.v t)) 0 := by
  simpa only [comp_apply,l.start] using K_der (l.step_x t s) (l.step_y t s)

theorem maximum {f : Plane → ℝ} (hc : ContinuousOn f (range l.z)) {S : Set Plane}
    (hS : IsClosed S) (hl : ∃ t, l.z t ∈ S) :
    ∃ t, l.z t ∈ S ∧ ∀ u, l.z u ∈ S → f (l.z u) ≤ f (l.z t) := by
  obtain ⟨i,hi⟩ := hl
  have he := (l.toLoop.compact.inter_right hS).exists_isMaxOn
    ⟨l.z i,mem_range_self i,hi⟩ (hc.mono inter_subset_left)
  obtain ⟨_,⟨⟨t,rfl⟩,ht⟩,hh⟩ := he
  exact ⟨t,ht,fun j hj => hh ⟨mem_range_self j,hj⟩⟩

theorem max_all {f : Plane → ℝ} (hc : ContinuousOn f (range l.z)) :
    ∃ t, ∀ u, f (l.z u) ≤ f (l.z t) := by
  obtain ⟨i,_,hh⟩ := l.maximum hc isClosed_univ ⟨0,mem_univ _⟩
  exact ⟨i,fun j => hh j (mem_univ _)⟩

theorem stationary {f : ℝ → ℝ} {t s d : ℝ} (hi : ∀ j, f j ≤ f t)
    (hd : HasDerivAt (fun i => f (l.clock t s i)) d 0) : d = 0 := by
  have hg : IsLocalMax (fun i => f (l.clock t s i)) 0 :=
    Filter.Eventually.of_forall (fun j => by dsimp only;rw [l.start];exact hi _)
  exact hg.hasDerivAt_eq_zero hd

theorem in_unit (h : PeriodicOrbit Concrete.system Γ) : ∃ t, 1/1000 ≤ Q (l.x t) (l.y t) := by
  obtain ⟨a,ha,hb⟩ := h.isCompact.exists_isMaxOn ⟨_,l.back 0⟩ continuous_fst.continuousOn
  obtain ⟨w,hw,hw',hd⟩ := path_through h ha 1
  rw [one_smul] at hd
  have hg : IsLocalMax (fun i => (w i).1) 0 :=
    Filter.Eventually.of_forall (fun j => by dsimp only;rw [hw];exact hb (hw' (mem_range_self j)))
  have hv := hg.hasDerivAt_eq_zero (first_der hd)
  have hf : xy a ∈ range l.z := by rw [l.image_eq];exact mem_image_of_mem _ ha
  obtain ⟨t,ht⟩ := hf
  refine ⟨t,?_⟩
  change 1/1000 ≤ Fixed.Chart.Q (l.z t).1 (l.z t).2
  rw [ht,Fixed.Chart.Q_formula]
  by_contra! hu
  have hr : 999/1000 ≤ rad (xy a) := by unfold rad; linarith only [hu]
  have h' : Outer a.1 a.2 := by
    unfold Outer
    rw [Rsq (confined h ha).1]
    have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg a.2)
    linarith only [hh,sq_nonneg a.2]
  exact h'.neg.ne hv

theorem if_low {s : ℝ} (hs : mass (l.x s) (l.y s) ≤ g/10) : l.small := by
  have val (t : ℝ) : abs (|l.sumJ t| - mass (l.x t) (l.y t)) ≤ 3300*Cap77.eps := by
    have he := (l.inside t).Jb (l.off t)
    have hh := (abs_abs_sub_abs_le_abs_sub _ _).trans he
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Wpos _).le (pow_nonneg (znn _ _) _))] at hh
    exact hh
  intro t
  unfold Low
  linarith only [hs,(abs_le.mp (val t)).1,(abs_le.mp (val s)).2,
    abs_sub_abs_le_abs_sub (l.sumJ t) (l.sumJ s),l.oscJ s t,ecmp,Cap77.eps_pos]
end ChartLoop

end
end Quartic77.Upper
