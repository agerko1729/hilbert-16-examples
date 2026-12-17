import Quartic75.Medium.MCIntegrandField
import Quartic75.Center.WCData

/-! # First and second partial bounds on an arbitrary open set -/
namespace WideChord.Dens
open Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

export MidChord.Dens (Pt FN atc line line_atc D HD prod plus rad lift)
variable {p : Pt} {i j : Bool} {a b c d e t x y : ℝ} {f g : FN} {S : Set Pt}

def Size (S : Set Pt) (f : FN) (a : ℝ) := ∀ p ∈ S, |f p| ≤ a

structure One (S : Set Pt) (f : FN) (a b : ℝ) : Prop where
  val : Size S f a
  der : ∀ i p, p ∈ S → ∃ v, |v| ≤ b ∧ HD i p f v

namespace One
theorem const (h : |x| ≤ a) : One S (fun _ => x) a 0 :=
  ⟨fun _ _ => h, fun _ _ _ => ⟨0,by simp,hasDerivAt_const _ _⟩⟩

theorem mono (h : One S f a b) (ha : a ≤ c) (hb : b ≤ d) : One S f c d := by
  refine ⟨fun p hp => (h.val p hp).trans ha, ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  exact ⟨v, hv.trans hb,hd⟩

theorem neg (h : One S f a b) : One S (fun z => -f z) a b := by
  refine ⟨fun p hp => by rw [abs_neg]; exact h.val p hp, ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  exact ⟨-v,by rwa [abs_neg],HasDerivAt.neg hd⟩

theorem add (h : One S f a b) (l : One S g c d) : One S (fun z => f z+g z) (a+c) (b+d) := by
  refine ⟨fun p hp => plus (h.val p hp) (l.val p hp), ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  obtain ⟨w,hw,ld⟩ := l.der i p hp
  exact ⟨v+w,plus hv hw,HasDerivAt.add hd ld⟩

theorem mul (h : One S f a b) (l : One S g c d) : One S (fun z => f z*g z) (a*c) (b*c+a*d) := by
  refine ⟨fun p hp => prod (h.val p hp) (l.val p hp), ?_⟩
  intro i p hp
  obtain ⟨v,hv,hd⟩ := h.der i p hp
  obtain ⟨w,hw,ld⟩ := l.der i p hp
  exact ⟨_, plus (prod hv (l.val p hp)) (prod (h.val p hp) hw),hd.mul ld⟩

theorem comp {u : ℝ → ℝ} (h : One S f a b) (hv : Size S (fun p => u (f p)) c)
    (hd : ∀ p, p ∈ S → HasDerivAt u (g p) (f p)) (hg : Size S g d) :
    One S (fun p => u (f p)) c (d*b) := by
  refine ⟨hv, ?_⟩
  intro i p hp
  obtain ⟨w,hw,hh⟩ := h.der i p hp
  exact ⟨_,prod (hg p hp) hw,hh.comp (hd p hp)⟩
end One

structure Two (S : Set Pt) (f : FN) (a b c : ℝ) : Prop where
  val : Size S f a
  der : ∀ i, ∃ g : FN, One S g b c ∧ ∀ p, p ∈ S → HD i p f (g p)

namespace Two

theorem one (h : Two S f a b c) : One S f a b := by
  refine ⟨h.val,?_⟩
  intro i p hp
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨g p,hg.val p hp,h' p hp⟩

theorem first (h : Two S f a b c) (i : Bool) (p : Pt) (hp : p ∈ S) : |D i f p| ≤ b := by
  obtain ⟨v,hv,h'⟩ := h.one.der i p hp
  rw [D, HasDerivAt.deriv h']
  exact hv

theorem second (h : Two S f a b c) (valid_open : IsOpen S) (i j : Bool) (p : Pt) (hp : p ∈ S) :
    |D j (D i f) p| ≤ c := by
  obtain ⟨g,hg,h'⟩ := h.der i
  obtain ⟨v,hv,h''⟩ := hg.der j p hp
  have hc : Continuous (line j p) := by
    cases j
    · exact continuous_const.prodMk continuous_id
    · exact continuous_id.prodMk continuous_const
  have hh : ∀ᶠ z in 𝓝 (atc j p), line j p z ∈ S := by
    have h₀ : line j p (atc j p) ∈ S := by rw [line_atc]; exact hp
    exact hc.continuousAt.eventually (valid_open.mem_nhds h₀)
  have he : (fun z => D i f (line j p z)) =ᶠ[𝓝 (atc j p)] fun z => g (line j p z) :=
    hh.mono fun z hz => HasDerivAt.deriv (h' _ hz)
  change |deriv _ _| ≤ c
  rw [he.deriv_eq, HasDerivAt.deriv h'']
  exact hv

theorem const (h : |x| ≤ a) : Two S (fun _ => x) a 0 0 :=
  ⟨fun _ _ => h, fun _ => ⟨_, One.const (by simp : |(0:ℝ)| ≤ 0), fun _ _ => hasDerivAt_const _ _⟩⟩

theorem mono (h : Two S f a b c) (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ t) : Two S f d e t := by
  refine ⟨fun p hp => (h.val p hp).trans ha,?_⟩
  intro i
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨g,hg.mono hb hc,h'⟩

theorem resize (h : Two S f a b c) (hv : Size S f d) : Two S f d b c := ⟨hv,h.der⟩

theorem neg (h : Two S f a b c) : Two S (fun p => -f p) a b c := by
  refine ⟨h.one.neg.val,?_⟩
  intro i
  obtain ⟨g,hg,h'⟩ := h.der i
  exact ⟨_,hg.neg,fun p hp => HasDerivAt.neg (h' p hp)⟩

theorem add (h : Two S f a b c) (l : Two S g d e t) :
    Two S (fun z => f z+g z) (a+d) (b+e) (c+t) := by
  refine ⟨(h.one.add l.one).val,?_⟩
  intro i
  obtain ⟨u,hu,h'⟩ := h.der i
  obtain ⟨v,hv,l'⟩ := l.der i
  exact ⟨_,hu.add hv,fun p hp => HasDerivAt.add (h' p hp) (l' p hp)⟩

theorem sub (h : Two S f a b c) (l : Two S g d e t) :
    Two S (fun z => f z-g z) (a+d) (b+e) (c+t) := by
  simpa only [sub_eq_add_neg] using h.add l.neg

theorem mul (h : Two S f a b c) (l : Two S g d e t) :
    Two S (fun z => f z*g z) (a*d) (b*d+a*e) (c*d+2*b*e+a*t) := by
  refine ⟨(h.one.mul l.one).val,?_⟩
  intro i
  obtain ⟨u,hu,h'⟩ := h.der i
  obtain ⟨v,hv,l'⟩ := l.der i
  have hp := (hu.mul l.one).add (h.one.mul hv)
  exact ⟨_,hp.mono le_rfl (le_of_eq (by ring)),fun p hp => (h' p hp).mul (l' p hp)⟩

theorem sq (h : Two S f a b c) : Two S (fun z => (f z)^2) (a*a) (b*a+a*b) (c*a+2*b*b+a*c) := by
  simpa only [pow_two] using h.mul h

theorem scale (h : Two S f a b c) (hx : |x| ≤ d) : Two S (fun z => x*f z) (d*a) (d*b) (d*c) := by
  simpa using (const hx).mul h

theorem comp {u : ℝ → ℝ} (h : Two S f a b c) (hv : Size S (fun p => u (f p)) d)
    (hd : ∀ p, p ∈ S → HasDerivAt u (g p) (f p)) (hg : One S g e t) :
    Two S (fun p => u (f p)) d (e*b) (t*b+e*c) := by
  refine ⟨hv,?_⟩
  intro i
  obtain ⟨v,hv,h'⟩ := h.der i
  exact ⟨_,hg.mul hv,fun p hp => (h' p hp).comp (hd p hp)⟩


end Two

def Low (S : Set Pt) (f : FN) (n : ℝ) := ∀ p, p ∈ S → 1/n ≤ f p

variable {n : ℝ}

theorem Low.pos (hl : Low S f n) (hn : 0 < n) (p : Pt) (hp : p ∈ S) : 0 < f p :=
  (one_div_pos.mpr hn).trans_le (hl p hp)

theorem Low.inv (hl : Low S f n) (hn : 0 < n) : Size S (fun p => (f p)⁻¹) n := by
  intro p hp
  have h := hl.pos hn p hp
  rw [abs_of_pos (inv_pos.mpr h), ← one_div, div_le_iff₀ h, mul_comm]
  exact (div_le_iff₀ hn).mp (hl p hp)

private theorem inv_der {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y⁻¹) (-(x⁻¹*x⁻¹)) x := by
  rw [← pow_two, inv_pow]
  exact hasDerivAt_inv hx.ne'

theorem One.inv (h : One S f a b) (hn : 0 < n) (hl : Low S f n) :
    One S (fun p => (f p)⁻¹) n (n*n*b) := by
  have hv := hl.inv hn
  refine h.comp (u := fun y => y⁻¹) hv (fun p hp => inv_der (hl.pos hn p hp)) ?_
  intro p hp
  rw [abs_neg]
  exact prod (hv p hp) (hv p hp)

namespace Two

theorem inv (h : Two S f a b c) (hn : 0 < n) (hl : Low S f n) :
    Two S (fun p => (f p)⁻¹) n (n*n*b) (2*n^3*b^2+n^2*c) := by
  have hp := h.one.inv hn hl
  have h' := h.comp (u := fun y => y⁻¹) (hl.inv hn)
    (fun p hv => inv_der (hl.pos hn p hv)) (hp.mul hp).neg
  exact h'.mono le_rfl le_rfl (le_of_eq (by ring))

theorem exp (h : Two S f a b c) (hs : Size S (fun p => Real.exp (f p)) 1) :
    Two S (fun p => Real.exp (f p)) 1 b (b^2+c) := by
  have hp := h.one.comp (u := Real.exp) hs (fun p _ => Real.hasDerivAt_exp (f p)) hs
  have hh := h.comp (u := Real.exp) hs (fun p _ => Real.hasDerivAt_exp (f p)) hp
  exact hh.mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

theorem log (h : Two S f a b c) (hl : Low S f 100) (hu : Size S f 1) :
    Two S (fun p => Real.log (f p)) 100 (100*b) (10000*b^2+100*c) := by
  have hv : Size S (fun p => Real.log (f p)) 100 := by
    intro p hp
    have hf := hl.pos (by norm_num) p hp
    have hh := le_of_abs_le (hl.inv (by norm_num) p hp)
    rw [abs_le]
    constructor
    · linarith only [hh,Real.one_sub_inv_le_log_of_pos hf]
    · linarith only [le_of_abs_le (hu p hp),Real.log_le_sub_one_of_pos hf]
  have hd := h.comp (u := Real.log) hv
    (fun p hp => Real.hasDerivAt_log (hl.pos (by norm_num) p hp).ne') (h.one.inv (by norm_num) hl)
  exact hd.mono le_rfl le_rfl (le_of_eq (by ring))

theorem sqrt (h : Two S f a b c) (hl : Low S f 10000) (hu : Size S f 1) :
    Two S (fun p => Real.sqrt (f p)) 1 (100*b) (10^6*b^2+100*c) := by
  let g := fun p => Real.sqrt (f p)
  have h₀ (p : Pt) (hp : p ∈ S) : 1/100 ≤ g p ∧ g p ≤ 1 :=
    rad ⟨hl p hp,le_of_abs_le (hu p hp)⟩
  have hg : Low S g 100 := fun p hp => (h₀ p hp).1
  have h₁ : Size S g 1 := fun p hp => by
    rw [abs_of_pos (hg.pos (by norm_num) p hp)]
    exact (h₀ p hp).2
  have hd (p : Pt) (hp : p ∈ S) : HasDerivAt Real.sqrt ((1/2)*(g p)⁻¹) (f p) := by
    apply (Real.hasDerivAt_sqrt (hl.pos (by norm_num) p hp).ne').congr_deriv
    dsimp only [g]
    rw [one_div,mul_inv_rev]
    ring
  have hhalf := One.const (S:=S) (show |(1/2:ℝ)| ≤ 1 by norm_num)
  have hi := hg.inv (by norm_num)
  have hv : Size S (fun p => (1/2)*(g p)⁻¹) 100 := by
    intro p hp
    simpa only [one_mul] using prod (hhalf.val p hp) (hi p hp)
  have hp := h.one.comp (u := Real.sqrt) h₁ hd hv
  have hh := h.comp (u := Real.sqrt) h₁ hd (hhalf.mul (hp.inv (by norm_num) hg))
  exact hh.mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

end Two
end
end WideChord.Dens
