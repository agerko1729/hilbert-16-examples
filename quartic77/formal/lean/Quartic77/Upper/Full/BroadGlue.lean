import Quartic77.Upper.Full.BroadEstimate

/-! Matching only the values at a partition point is sufficient.
On each closed interval the derivative is taken from the right. -/
namespace Whole77.Broad
open Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
variable {a b c : ℝ}

def paste {α : Type} (b : ℝ) (f g : ℝ → α) (x : ℝ) := if x < b then f x else g x
theorem paste_left {α : Type} {f g : ℝ → α} (h : f b = g b) {x : ℝ} (he : x≤b) :
    paste b f g x=f x := by
  rcases he.eq_or_lt with ht|ht
  · subst x;rw [paste,if_neg (lt_irrefl _),h]
  · rw [paste,if_pos ht]
theorem paste_right {α : Type} {f g : ℝ → α} {x : ℝ} (he : b≤x) : paste b f g x=g x :=
  if_neg he.not_gt

def Trace.join (b : ℝ) (p q : Trace) : Trace := ⟨paste b p.val q.val,paste b p.speed q.speed⟩
theorem Trace.OK.join {p q : Trace} (hp : p.OK a b) (hq : q.OK b c)
    (h₁ : a≤b) (h₂ : b≤c) (hm : p.val b=q.val b) : (Trace.join b p q).OK a c := by
  have hu : ContinuousOn (Trace.join b p q).val (Icc a b) :=
    hp.1.congr (fun _ ht => paste_left hm ht.2)
  have hv : ContinuousOn (Trace.join b p q).val (Icc b c) :=
    hq.1.congr (fun _ ht => paste_right ht.1)
  constructor
  · rw [←Icc_union_Icc_eq_Icc h₁ h₂];exact hu.union_of_isClosed hv isClosed_Icc isClosed_Icc
  · intro t ht
    change HasDerivWithinAt (paste b p.val q.val) (paste b p.speed q.speed t) (Ici t) t
    by_cases he : t < b
    · have hh : ∀ᶠ x in 𝓝[Ici t] t, paste b p.val q.val x=p.val x :=
        ((eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds).mono (fun _ hz => if_pos hz)
      rw [show paste b p.speed q.speed t=p.speed t from if_pos he]
      exact (hp.2 t ⟨ht.1,he.le⟩).congr_of_eventuallyEq hh (if_pos he)
    · rw [paste_right (le_of_not_gt he)]
      exact (hq.2 t ⟨le_of_not_gt he,ht.2⟩).congr (fun _ hz => paste_right ((le_of_not_gt he).trans hz)) (if_neg he)

structure Port where
  v : ℝ
  a : ℝ
  z : ℝ

def Proposal.port (P : Proposal) (t : ℝ) : Port := ⟨P.v.val t,P.a.val t,P.z.val t⟩
def Proposal.join (b : ℝ) (P Q : Proposal) : Proposal :=
  ⟨Trace.join b P.v Q.v,Trace.join b P.a Q.a,Trace.join b P.z Q.z⟩
structure Part (L : Label) (h a b : ℝ) (P : Proposal) : Prop where
  order : a<b
  v : P.v.OK a b
  amp : P.a.OK a b
  z : P.z.OK a b
  initial : 0∈Icc a b → P.v.val 0=1
  est : ∀ t∈Icc a b, Proposed P L h t (r h^12/10^50)

theorem Proposed.restrict {L : Label} {h t δ : ℝ} {P Q : Proposal} (hp : Proposed P L h t δ)
    (v : Q.v.val t=P.v.val t) (vd : Q.v.speed t=P.v.speed t) (u : Q.a.val t=P.a.val t)
    (ud : Q.a.speed t=P.a.speed t) (s : Q.z.speed t=P.z.speed t) : Proposed Q L h t δ := by
  constructor
  · rw [v];exact hp.shape
  · rw [vd];exact hp.velocity
  · rw [u];exact hp.gauge
  · rw [ud];exact hp.guide
  · rw [s];exact hp.score
  · rw [v,vd];exact hp.turned
  · rw [v,ud];exact hp.guided
  · rw [v,vd,u,ud,s];exact hp.tested

theorem Part.join {L : Label} {h : ℝ} {P Q : Proposal} (hp : Part L h a b P) (hq : Part L h b c Q)
    (hm : P.port b=Q.port b) : Part L h a c (Proposal.join b P Q) := by
  refine ⟨hp.order.trans hq.order,hp.v.join hq.v hp.order.le hq.order.le (congrArg Port.v hm),
    hp.amp.join hq.amp hp.order.le hq.order.le (congrArg Port.a hm),
    hp.z.join hq.z hp.order.le hq.order.le (congrArg Port.z hm),?_,?_⟩
  · intro ht
    by_cases hl : 0<b
    · exact (if_pos hl).trans (hp.initial ⟨ht.1,hl.le⟩)
    · exact (if_neg hl).trans (hq.initial ⟨le_of_not_gt hl,ht.2⟩)
  · intro t ht
    by_cases hl : t<b
    · exact (hp.est t ⟨ht.1,hl.le⟩).restrict (if_pos hl) (if_pos hl) (if_pos hl) (if_pos hl) (if_pos hl)
    · exact (hq.est t ⟨le_of_not_gt hl,ht.2⟩).restrict (if_neg hl) (if_neg hl) (if_neg hl) (if_neg hl) (if_neg hl)

def Piece (L : Label) (h a b : ℝ) (start stop : Port) : Prop :=
  ∃ P, Part L h a b P ∧ P.port a=start ∧ P.port b=stop

theorem Piece.join {L : Label} {h : ℝ} {start between stop : Port}
    (p : Piece L h a b start between) (q : Piece L h b c between stop) : Piece L h a c start stop := by
  obtain ⟨P,hp,he,hm⟩ := p
  obtain ⟨Q,hq,hl,hn⟩ := q
  refine ⟨Proposal.join b P Q,hp.join hq (hm.trans hl.symm),?_,?_⟩
  · simpa only [Proposal.port,Proposal.join,Trace.join,paste,if_pos hp.order] using he
  · simpa only [Proposal.port,Proposal.join,Trace.join,paste,if_neg hq.order.le.not_gt] using hn

theorem Piece.done {L : Label} {h : ℝ} (hh : h∈strip) {start stop : Port}
    (p : Piece L h (-1) 1 start stop) (ha : stop.a = -start.a)
    (hz : r h^10/10^9 ≤ stop.z-start.z+L.residue h*Real.pi) : Verified h := by
  obtain ⟨P,hp,he,hm⟩ := p
  rw [←he,←hm] at ha hz
  exact ⟨P,L,⟨hh,hp.v,hp.amp,hp.z,hp.initial (by norm_num),ha,hp.est⟩,hz⟩

end
end Whole77.Broad
