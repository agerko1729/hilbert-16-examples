import Quartic77.Upper.Step
import Quartic77.Upper.Chart

/-! Off a closed curve the integral of a smoothed ray crossing is locally constant. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Loop
open MeasureTheory
variable (l : Loop) {p q : Plane} {r s : ℝ}

def Safe (p : Plane) (r : ℝ) : Prop := 0 < r ∧ ∀ t, r ≤ dist (l.z t) p

theorem safe_of (hp : p ∉ range l.z) : ∃ r, l.Safe p r := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp l.compact.isClosed.isOpen_compl p hp
  exact ⟨r,hr,fun t => le_of_not_gt (fun ht => hu ht (mem_range_self t))⟩

theorem safe_ne (h : l.Safe p r) : p ∉ range l.z := by
  rintro ⟨t,rfl⟩
  have he := h.2 t
  rw [dist_self] at he
  exact h.1.not_ge he

theorem safe_down (h : l.Safe p r) (hs : 0 < s) (hg : dist q p + s ≤ r) : l.Safe q s :=
  ⟨hs,fun t => by linarith only [h.2 t,dist_triangle (l.z t) q p,hg]⟩

def X (r a t : ℝ) := Step.jump r a (l.z t).1
def Y (r b t : ℝ) := Step.jump r b (l.z t).2
def dx (r a t : ℝ) := Step.bump r a (l.z t).1*(l.V t).1
def dy (r b t : ℝ) := Step.bump r b (l.z t).2*(l.V t).2

theorem X_der (r a t : ℝ) : HasDerivAt (l.X r a) (l.dx r a t) t :=
  (Step.bd r a _).comp t (first_der (l.der t))
theorem Y_der (r a t : ℝ) : HasDerivAt (l.Y r a) (l.dy r a t) t :=
  (Step.bd r a _).comp t (second_der (l.der t))

def cross (p : Plane) (r t : ℝ) := l.dx r p.1 t*l.Y r p.2 t
def number (p : Plane) (r : ℝ) := ∫ t in (0:ℝ)..l.T, l.cross p r t
theorem cross_cont (p : Plane) (r : ℝ) : Continuous (l.cross p r) :=
  (((Step.bump_c r p.1).comp (continuous_fst.comp l.continuous)).mul
    (continuous_fst.comp l.cont)).mul ((Step.jump_c r p.2).comp (continuous_snd.comp l.continuous))

theorem ends : l.z l.T = l.z 0 := by simpa using l.repeatZ 0

theorem number_eq (h : l.Safe p r) (hs : 0 < s) (hg : dist q p + s ≤ r) :
    l.number p r = l.number q s := by
  rw [Prod.dist_eq, Real.dist_eq,Real.dist_eq] at hg
  have ha : |q.1-p.1| + s ≤ r := (add_le_add_left (le_max_left _ _) _).trans hg
  have hb : |q.2-p.2| + s ≤ r := (add_le_add_left (le_max_right _ _) _).trans hg
  let F := fun t => (l.X r p.1 t-l.X s q.1 t)*l.Y r p.2 t
  have hf (t : ℝ) : HasDerivAt F (l.cross p r t - l.cross q s t) t := by
    apply (((l.X_der r p.1 t).sub (l.X_der s q.1 t)).mul (l.Y_der r p.2 t)).congr_deriv
    have hd := h.2 t
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,le_max_iff] at hd
    change (_ - _) * _ + (l.X r p.1 t-l.X s q.1 t)*_ = _
    unfold cross
    rcases hd with hx|hy
    · have hu : s ≤ |(l.z t).1-q.1| := by
        linarith only [hx,ha,abs_sub_le (l.z t).1 q.1 p.1]
      have he : l.X r p.1 t = l.X s q.1 t := Step.same h.1 hs ha hx
      have hz : l.dx s q.1 t = 0 := by rw [dx,Step.bump_far hs hu,zero_mul]
      rw [he,hz];ring
    · have he : l.Y r p.2 t = l.Y s q.2 t := Step.same h.1 hs hb hy
      have hz : l.dy r p.2 t = 0 := by rw [dy,Step.bump_far h.1 hy,zero_mul]
      rw [he,hz];ring
  have h₁ := (l.cross_cont p r).intervalIntegrable (μ:=volume) 0 l.T
  have h₂ := (l.cross_cont q s).intervalIntegrable (μ:=volume) 0 l.T
  have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (h₁.sub h₂)
  have he : F l.T=F 0 := by simp only [F,X,Y,l.ends]
  rw [he,sub_self,intervalIntegral.integral_sub h₁ h₂] at h₃
  exact sub_eq_zero.mp h₃

def index (p : Plane) : ℝ := by
  classical
  exact if h : p ∉ range l.z then l.number p (l.safe_of h).choose else 0

theorem index_eq (h : l.Safe p r) : l.index p = l.number p r := by
  have hp := l.safe_ne h
  rw [index,dif_pos hp]
  have hs := (l.safe_of hp).choose_spec
  rcases le_total r (l.safe_of hp).choose with a|a
  · exact l.number_eq hs h.1 (by simpa using a)
  · exact (l.number_eq h hs.1 (by simpa using a)).symm

theorem step_index (h : l.Safe p r) (hg : dist q p < r) : l.index q = l.index p := by
  have hs : 0 < r-dist q p := sub_pos.mpr hg
  have he : dist q p + (r-dist q p) ≤ r := by linarith only []
  rw [l.index_eq (l.safe_down h hs he),l.index_eq h,l.number_eq h hs he]

theorem local_index (hp : p ∉ range l.z) : ∀ᶠ q in 𝓝 p, l.index q = l.index p := by
  obtain ⟨r,hr⟩ := l.safe_of hp
  exact Filter.mem_of_superset (Metric.ball_mem_nhds p hr.1) (fun q hq => l.step_index hr hq)

end Loop

end
end Quartic77.Upper
