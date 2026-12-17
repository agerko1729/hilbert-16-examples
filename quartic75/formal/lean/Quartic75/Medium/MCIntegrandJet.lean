import Quartic75.Medium.MCData

/-!
# Bounds through order two on the open chord rectangle

A first partial is represented by a function on the whole rectangle.
This permits a second differentiation along either coordinate line.
-/
namespace MidChord.Dens
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

abbrev Pt := ℝ × ℝ
abbrev FN := Pt → ℝ
def Valid (p : Pt) := p.1 ∈ domain ∧ p.2 ∈ right

theorem valid_open : IsOpen {p | Valid p} :=
  (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)

def atc (i : Bool) (p : Pt) : ℝ := if i then p.1 else p.2
def line (i : Bool) (p : Pt) (t : ℝ) : Pt := if i then (t,p.2) else (p.1,t)
theorem line_atc (i : Bool) (p : Pt) : line i p (atc i p) = p := by
  cases i <;> rfl

def D (i : Bool) (f : FN) (p : Pt) := deriv (fun t => f (line i p t)) (atc i p)
def HD (i : Bool) (p : Pt) (f : FN) (v : ℝ) :=
  HasDerivAt (fun t => f (line i p t)) v (atc i p)

variable {p : Pt} {i j : Bool} {a b c d e t x y : ℝ} {f g : FN}

theorem HD.mul (h : HD i p f x) (k : HD i p g y) :
    HD i p (fun z => f z*g z) (x*g p+f p*y) := by
  have hk := (show HasDerivAt _ _ _ from h).mul k
  simp only [line_atc] at hk
  exact hk

theorem HD.comp {u : ℝ → ℝ} (h : HD i p f x) (k : HasDerivAt u y (f p)) :
    HD i p (fun z => u (f z)) (y*x) := by
  have h' : HasDerivAt u y (f (line i p (atc i p))) := by rw [line_atc]; exact k
  exact h'.comp (h := fun t => f (line i p t)) _ h

def Size (f : FN) (a : ℝ) := ∀ p, Valid p → |f p| ≤ a

theorem prod {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul h l (abs_nonneg _) ((abs_nonneg _).trans h)

theorem plus {a b x y : ℝ} (h : |x| ≤ a) (l : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h l)

structure One (f : FN) (a b : ℝ) : Prop where
  val : Size f a
  der : ∀ i p, Valid p → ∃ v, |v| ≤ b ∧ HD i p f v

namespace One
theorem const (h : |x| ≤ a) : One (fun _ => x) a 0 :=
  ⟨fun _ _ => h, fun _ _ _ => ⟨0,by simp,hasDerivAt_const _ _⟩⟩

theorem mono (h : One f a b) (ha : a ≤ c) (hb : b ≤ d) : One f c d := by
  refine ⟨fun p hp => (h.val p hp).trans ha, ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  exact ⟨v, hv.trans hb,hd⟩

theorem neg (h : One f a b) : One (fun z => -f z) a b := by
  refine ⟨fun p hp => by rw [abs_neg]; exact h.val p hp, ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  exact ⟨-v,by rwa [abs_neg],HasDerivAt.neg hd⟩

theorem add (h : One f a b) (l : One g c d) : One (fun z => f z+g z) (a+c) (b+d) := by
  refine ⟨fun p hp => plus (h.val p hp) (l.val p hp), ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  obtain ⟨w,hw,ld⟩ := l.der i p hp
  exact ⟨v+w,plus hv hw,HasDerivAt.add hd ld⟩

theorem mul (h : One f a b) (l : One g c d) : One (fun z => f z*g z) (a*c) (b*c+a*d) := by
  refine ⟨fun p hp => prod (h.val p hp) (l.val p hp), ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  obtain ⟨w,hw,ld⟩ := l.der i p hp
  exact ⟨_, plus (prod hv (l.val p hp)) (prod (h.val p hp) hw),hd.mul ld⟩

theorem comp {u : ℝ → ℝ} (h : One f a b) (hv : Size (fun p => u (f p)) c)
    (hd : ∀ p, Valid p → HasDerivAt u (g p) (f p)) (hg : Size g d) :
    One (fun p => u (f p)) c (d*b) := by
  refine ⟨hv, ?_⟩
  intro i p hp
  obtain ⟨w,hw,hh⟩ := h.der i p hp
  exact ⟨_,prod (hg p hp) hw,hh.comp (hd p hp)⟩
end One

structure Two (f : FN) (a b c : ℝ) : Prop where
  val : Size f a
  der : ∀ i, ∃ g : FN, One g b c ∧ ∀ p, Valid p → HD i p f (g p)

namespace Two

theorem one (h : Two f a b c) : One f a b := by
  refine ⟨h.val,?_⟩
  intro i p hp
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨g p,hg.val p hp,h' p hp⟩

theorem first (h : Two f a b c) (i : Bool) (p : Pt) (hp : Valid p) : |D i f p| ≤ b := by
  obtain ⟨v,hv,h'⟩ := h.one.der i p hp
  rw [D, HasDerivAt.deriv h']
  exact hv

theorem second (h : Two f a b c) (i j : Bool) (p : Pt) (hp : Valid p) :
    |D j (D i f) p| ≤ c := by
  obtain ⟨g,hg,h'⟩ := h.der i
  obtain ⟨v,hv,h''⟩ := hg.der j p hp
  have hc : Continuous (line j p) := by
    cases j
    · exact continuous_const.prodMk continuous_id
    · exact continuous_id.prodMk continuous_const
  have hh : ∀ᶠ z in 𝓝 (atc j p), Valid (line j p z) := by
    have h₀ : Valid (line j p (atc j p)) := by rw [line_atc]; exact hp
    exact hc.continuousAt.eventually (valid_open.mem_nhds h₀)
  have he : (fun z => D i f (line j p z)) =ᶠ[𝓝 (atc j p)] fun z => g (line j p z) :=
    hh.mono fun z hz => HasDerivAt.deriv (h' _ hz)
  change |deriv _ _| ≤ c
  rw [he.deriv_eq, HasDerivAt.deriv h'']
  exact hv

theorem const (h : |x| ≤ a) : Two (fun _ => x) a 0 0 :=
  ⟨fun _ _ => h, fun _ => ⟨_, One.const (by simp : |(0:ℝ)| ≤ 0), fun _ _ => hasDerivAt_const _ _⟩⟩

theorem mono (h : Two f a b c) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ t) : Two f d e t := by
  refine ⟨fun p hp => (h.val p hp).trans ha,?_⟩
  intro i
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨g,hg.mono hb hc,h'⟩

theorem resize (h : Two f a b c) (hv : Size f d) : Two f d b c := ⟨hv,h.der⟩

theorem neg (h : Two f a b c) : Two (fun p => -f p) a b c := by
  refine ⟨h.one.neg.val,?_⟩
  intro i
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨_,hg.neg,fun p hp => HasDerivAt.neg (h' p hp)⟩

theorem add (h : Two f a b c) (l : Two g d e t) :
    Two (fun z => f z+g z) (a+d) (b+e) (c+t) := by
  refine ⟨(h.one.add l.one).val,?_⟩
  intro i
  obtain ⟨u,hu,h'⟩ := h.der i
  obtain ⟨v,hv,l'⟩ := l.der i
  exact ⟨_,hu.add hv,fun p hp => HasDerivAt.add (h' p hp) (l' p hp)⟩

theorem sub (h : Two f a b c) (l : Two g d e t) :
    Two (fun z => f z-g z) (a+d) (b+e) (c+t) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

theorem mul (h : Two f a b c) (l : Two g d e t) :
    Two (fun z => f z*g z) (a*d) (b*d+a*e) (c*d+2*b*e+a*t) := by
  refine ⟨(h.one.mul l.one).val,?_⟩
  intro i
  obtain ⟨u,hu,h'⟩ := h.der i
  obtain ⟨v,hv,l'⟩ := l.der i
  have hp := (hu.mul l.one).add (h.one.mul hv)
  exact ⟨_,hp.mono le_rfl (le_of_eq (by ring)),fun p hp => (h' p hp).mul (l' p hp)⟩

theorem sq (h : Two f a b c) : Two (fun z => (f z)^2) (a*a) (b*a+a*b) (c*a+2*b*b+a*c) := by
  simpa only [pow_two] using h.mul h

theorem scale (h : Two f a b c) (hx : |x| ≤ d) : Two (fun z => x*f z) (d*a) (d*b) (d*c) := by
  simpa using (const hx).mul h

theorem comp {u : ℝ → ℝ} (h : Two f a b c) (hv : Size (fun p => u (f p)) d)
    (hd : ∀ p, Valid p → HasDerivAt u (g p) (f p)) (hg : One g e t) :
    Two (fun p => u (f p)) d (e*b) (t*b+e*c) := by
  refine ⟨hv,?_⟩
  intro i
  obtain ⟨v,hv,h'⟩ := h.der i
  exact ⟨_,hg.mul hv,fun p hp => (h' p hp).comp (hd p hp)⟩

end Two
end
end MidChord.Dens
