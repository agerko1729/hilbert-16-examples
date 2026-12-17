import Quartic77.Upper.Detect.Trace
import Quartic77.Upper.Detect.Error

/-! An exterior primitive with the ray and the two wall pieces spliced into it. -/
namespace Quartic77.Upper
open Quartic75.Dynamics Set Filter Function
open scoped Topology
noncomputable section
set_option autoImplicit false

namespace Detect
open Fixed
set_option maxRecDepth 8192
open Peak77.Nominal (uD uD_cont prim)
variable {Γ : Set Plane}

def up (l : ChartLoop Γ) (F t : ℝ) := prim (uD F) (𝒬 l t)
def arc (l : ChartLoop Γ) (F s t : ℝ) := primB (l.x t) (l.y t)+lowerPrimitive l F t-s*up l F t
def corr (l : ChartLoop Γ) (F : ℝ) (j : Bool) (t : ℝ) := potW (l.x t) (l.y t)-arc l F (sign j) t
def valA (l : ChartLoop Γ) (F s t : ℝ) := pullA F s (l.x t) (l.y t) (l.V t).1 (l.V t).2
def valW (l : ChartLoop Γ) (t : ℝ) := pullW (l.x t) (l.y t) (l.V t).1 (l.V t).2
def valU (l : ChartLoop Γ) (F t : ℝ) := uD F (𝒬 l t)*Clear.dq (l.x t) (l.y t) (l.V t).1 (l.V t).2

variable {l : ChartLoop Γ} {F : ℝ} {i k : Bool}
theorem Route.up_der (h : Route l F) (t : ℝ) : HasDerivAt (up l F) (valU l F t) t :=
  (prim_der (uD_cont F) (show 0 < 𝒬 l t from (h.point t).posQ)).comp t (dq l t)
theorem Route.arc_der (h : Route l F) (s t : ℝ) : HasDerivAt (arc l F s) (valA l F s t) t := by
  have hv := base_der (x:=l.x) (y:=l.y) (first_der (l.der t)) (second_der (l.der t)) (h.point t).area
  apply ((hv.add (h.w_der t)).sub ((h.up_der t).const_mul s)).congr_deriv
  simp only [valU,valA,pullA,cZ,𝒲,𝒬]
  ring
theorem Route.corr_der (h : Route l F) (j : Bool) (t : ℝ) (hs : |L (l.y t)| ≤ clip) :
    HasDerivAt (corr l F j) (valW l t-valA l F (sign j) t) t :=
  (wall_der (x:=l.x) (y:=l.y) (first_der (l.der t)) (second_der (l.der t))
    ((h.point t).wall hs)).sub (h.arc_der _ _)

namespace Trace
variable (p : Trace l F i k)
def radial (t : ℝ) := arc l F (sign k) t+2*sign k*p.ray.subarc (up l F) t
def edge (j : Bool) := (p.wall j).subarc (corr l F j)
def augmented (t : ℝ) := p.radial t+p.edge true t+p.edge false t
def rise := 2*sign k*(up l F p.ray.b-up l F p.ray.a)
def slip (j : Bool) := corr l F j (p.wall j).b-corr l F j (p.wall j).a

theorem aug_cont : Continuous p.augmented := by
  have hv : Continuous (arc l F (sign k)) := continuous_iff_continuousAt.mpr
    fun t => (p.route.arc_der _ t).continuousAt
  have hu : Continuous (p.ray.subarc (up l F)) :=
    p.ray.cont fun _ t _ => (p.route.up_der t).continuousAt
  have he (j : Bool) : Continuous (p.edge j) := (p.wall j).cont
    fun hr t ht => (p.route.corr_der j t (p.in_gate hr ht).2.1).continuousAt
  exact ((hv.add (continuous_const.mul hu)).add (he true)).add (he false)

theorem rad_der (t : ℝ) : HasDerivWithinAt p.radial (valA l F (p.side t) t) (Ici t) t := by
  have ht := (p.route.arc_der (sign k) t).hasDerivWithinAt (s:=Ici t)
  by_cases hh : p.ray.live t
  · apply (ht.add ((p.ray.awake hh (p.route.up_der t)).const_mul (2*sign k))).congr_deriv
    rw [side,if_pos hh]
    simp only [valA,pullA,cZ,valU,𝒬];ring
  apply (ht.add ((p.ray.asleep (h:=up l F) hh).const_mul (2*sign k))).congr_deriv
  rw [side,if_neg hh,mul_zero,add_zero]

theorem aug_der (t : ℝ) (ht : t∈Ico 0 l.T) :
    ∃ a,HasDerivWithinAt p.augmented a (Ici t) t ∧ |a-l.turn t| ≤ error l t := by
  have ht' : t∈Icc 0 l.T := ⟨ht.1,ht.2.le⟩
  have ha := p.rad_der t
  have yes (j : Bool) (h : (p.wall j).live t) :
      HasDerivWithinAt (p.edge j) (valW l t-valA l F (p.side t) t) (Ici t) t := by
    rw [p.match_side ht' h]
    exact (p.wall j).awake h (p.route.corr_der _ _ (p.open_gate h).2.1)
  have no (j : Bool) (h : ¬(p.wall j).live t) : HasDerivWithinAt (p.edge j) 0 (Ici t) t :=
    (p.wall j).asleep h
  by_cases hu : (p.wall true).live t
  · have hn : ¬ (p.wall false).live t := by
      intro he
      have hv := (p.match_side ht' hu).symm.trans (p.match_side ht' he)
      norm_num [sign] at hv
    refine ⟨valW l t,?_,p.route.wall_error t (p.open_gate hu).2.1⟩
    apply ((ha.add (yes true hu)).add (no false hn)).congr_deriv
    ring
  by_cases hv : (p.wall false).live t
  · refine ⟨valW l t,?_,p.route.wall_error t (p.open_gate hv).2.1⟩
    apply ((ha.add (no true hu)).add (yes false hv)).congr_deriv
    ring
  refine ⟨valA l F (p.side t) t,?_,p.route.free_error t (p.side_abs t) (p.side_value ht') ?_⟩
  · apply ((ha.add (no true hu)).add (no false hv)).congr_deriv
    ring
  intro j
  cases j
  · exact p.closed_gate ht' hv
  · exact p.closed_gate ht' hu

theorem balance : |p.rise+p.slip true+p.slip false| ≤ Clear.dec 600000 := by
  have he : arc l F (sign k) l.T=arc l F (sign k) 0 := by
    unfold arc lowerPrimitive up 𝒬 𝒲 ChartLoop.x ChartLoop.y;rw [l.toLoop.ends]
  have ht := p.route.fence p.aug_cont.continuousOn p.aug_der
  have hh : p.augmented l.T-p.augmented 0=p.rise+p.slip true+p.slip false := by
    unfold augmented radial edge rise slip
    rw [←p.ray.subarc_end,←(p.wall true).subarc_end,←(p.wall false).subarc_end,he]
    ring
  rwa [hh] at ht
end Trace
end Detect

end
end Quartic77.Upper
