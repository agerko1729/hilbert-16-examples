import Quartic77.Full.FORealPoint

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CertReal
open Filter MeasureTheory
open scoped Topology
variable {k : Label} {T : Tree} {P : Box} {w : ℝ}

lemma Box.pull (P : Box) (f : ℝ → ℝ) :
    (∫ j in (-1:ℝ)..1, P.i*f (P.t j)) = ∫ t in P.lo..P.hi, f t := by
  have he := intervalIntegral.smul_integral_comp_add_mul (a:=(-1:ℝ)) (b:=1) f P.i ((P.lo+P.hi)/2)
  rw [intervalIntegral.integral_const_mul]
  change P.i*(∫ j in (-1:ℝ)..1, f (P.t j)) = ∫ t in P.t (-1)..P.t 1, f t at he
  rwa [Box.t_left,Box.t_right] at he

lemma Box.Valid.integral (hp : P.Valid k) (hk : k.Valid) (hw : Inside k w) :
    arc (scoreDiff P k) (-1) 1 w = P.F 1 w - P.F (-1) w - arc (regular k) P.lo P.hi w := by
  have hf := (smooth_d hp.F_smooth w).cont.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hu := ((hk.smooth hw).pull P).cont.intervalIntegrable (μ:=volume) (-1:ℝ) 1
  have hd (j : ℝ) : HasDerivAt (fun z => P.F z w) (d1 P.F j w) j :=
    d1_has (hp.F_smooth.contDiffAt.differentiableAt (by norm_num))
  unfold arc scoreDiff
  rw [intervalIntegral.integral_sub hf hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun j _ => hd j) hf,
    Box.pull P (fun t => regular k t w)]

def Tree.loss (T : Tree) (k : Label) (w : ℝ) :=
  T.score w - arc (regular k) T.first.lo T.last.hi w

lemma Tree.loss_both (S T : Tree) (hj : Join S.last T.first) (hk : k.Valid) (hw : Inside k w) :
    (S.both T).loss k w = S.loss k w+T.loss k w := by
  have hu := (hk.smooth hw).cont
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hu.intervalIntegrable (μ:=volume) S.first.lo S.last.hi)
    (hu.intervalIntegrable (μ:=volume) S.last.hi T.last.hi)
  change _ + _ = arc (regular k) S.first.lo T.last.hi w at hi
  simp only [loss,score,first,last]
  rw [←hi,←hj.meet]
  unfold arc
  ring

lemma Size.add {f g : ℝ → ℝ} {C D : ℝ} (hf : Size C f w) (hg : Size D g w)
    (dh : DifferentiableAt ℝ f w) (dg : DifferentiableAt ℝ g w) :
    Size (C+D) (fun z => f z+g z) w := by
  refine ⟨Full77.ArcSize.plus hf.val hg.val,?_⟩
  rw [deriv_fun_add dh dg]
  exact Full77.ArcSize.plus hf.der hg.der

theorem Tree.bound (hk : k.Valid) (hw : Inside k w) (hj : T.Rel Join)
    (hp : ∀ P, T.Has P → P.Valid k)
    (hm : ∀ P, T.Has P → ∀ j∈span, Size (1/10^355) (scoreDiff P k j) w) :
    DifferentiableAt ℝ (T.loss k) w ∧ Size ((T.size:ℝ)*2/10^355) (T.loss k) w := by
  induction T with
  | leaf P =>
    have hs : Smooth (scoreDiff P k) w := (smooth_d (hp P rfl).F_smooth w).sub ((hk.smooth hw).pull P)
    have he : (leaf P).loss k =ᶠ[𝓝 w] arc (scoreDiff P k) (-1) 1 :=
      (hk.event hw).mono (fun z hz => ((hp P rfl).integral hk hz).symm)
    have ho : (-1:ℝ) ≤ 1 := by norm_num
    have ha := hs.arc_size (by norm_num [span]) (by norm_num [span]) ho (hm P rfl)
    exact ⟨(hs.arc_der ho).differentiableAt.congr_of_eventuallyEq he,(ha.congr he).mono (by norm_num [size])⟩
  | both S T ih ih' =>
    obtain ⟨ds,hs⟩ := ih hj.1 (fun P h => hp P (Or.inl h)) (fun P h => hm P (Or.inl h))
    obtain ⟨dt,ht⟩ := ih' hj.2.1 (fun P h => hp P (Or.inr h)) (fun P h => hm P (Or.inr h))
    have he : (S.both T).loss k =ᶠ[𝓝 w] (fun z => S.loss k z + T.loss k z) :=
      (hk.event hw).mono (fun z hz => loss_both S T hj.2.2 hk hz)
    refine ⟨(ds.add dt).congr_of_eventuallyEq he,((hs.add ht ds dt).congr he).mono ?_⟩
    rw [size,Nat.cast_add]
    exact le_of_eq (by ring)

lemma Tree.score_diff (h : ∀ P, T.Has P → P.Valid k) : DifferentiableAt ℝ T.score w := by
  induction T with
  | leaf P => exact (diffW (h P rfl).F_smooth).sub (diffW (h P rfl).F_smooth)
  | both _ _ ih it => exact (ih (fun P hP => h P (Or.inl hP))).add (it (fun P hP => h P (Or.inr hP)))

lemma Valid.value_diff (h : Valid T k) (hw : w∈dom) : DifferentiableAt ℝ (value T k) w := by
  have ha := (Real.hasDerivAt_sqrt (dom_pos hw).ne').differentiableAt
  exact (Tree.score_diff h.panel).add ((ha.mul (h.label.V_smooth.differentiable (by norm_num) w)).const_mul _)

lemma period_diff (hw : w∈dom) : DifferentiableAt ℝ (fun z => period (H z)) w :=
  ((Smooth.level (fun t _ hh => density_smooth t hh) (H_strip hw)).arc_der
    (show (-1:ℝ) ≤ 1 by norm_num)).differentiableAt

theorem Valid.correct_of_rooted (h : Valid T k) (hr : Rooted T) (hw : w∈dom) :
    Close (1/10^350) (value T k) (fun z => period (H z)) w := by
  have hs := h.label.inside hw
  have ht := (Tree.bound h.label hs h.join h.panel (fun _ hp _ hj => h.point hr hp hj hw)).2
  have he : (fun z => value T k z-period (H z)) =ᶠ[𝓝 w] T.loss k := by
    filter_upwards [h.label.event hs] with z hz
    rw [Tree.loss,h.first,h.last,h.label.period hz,value]
    ring
  have hn : (T.size:ℝ) ≤ 1000 := by exact_mod_cast h.count
  exact Close.of_size (h.value_diff hw) (period_diff hw) ((ht.congr he).mono (by linarith only [hn]))

end CertReal

end
end Full77
