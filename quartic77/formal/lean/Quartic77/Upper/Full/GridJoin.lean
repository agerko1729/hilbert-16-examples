import Quartic77.Upper.Full.GridTrace

/-! Assembly of the angular arcs over a whole interval of heights. -/
namespace Whole77.Broad
open Full77.Level (Rows val atT S Sp)
open MidChord.Poly (P wt ev)
set_option autoImplicit false

structure Edge where
  t : ℚ
  v : P
  a : P
  z : P
  deriving DecidableEq

def Panel.edge (A : Panel) (t : ℚ) (i : ℤ) : Edge :=
  ⟨t,Bivariate.compact (atT A.v i),Bivariate.compact (atT A.a i),Bivariate.compact (atT A.z i)⟩
def Panel.start (A : Panel) := A.edge A.lo (-1)
def Panel.stop (A : Panel) := A.edge A.hi 1

def Slab.fit (s : Slab) : Prop :=
  wt s.b ≤ 2000*S ∧ 4*wt (MidChord.Poly.plus s.ρ [-S]) ≤ 3*S ∧
  2*wt s.β ≤ S ∧ wt s.V ≤ S
  deriving Decidable

def Run.ordinary (u : Run) (s : Slab) : Prop :=
  0 < s.slope ∧ s.slope ≤ s.center ∧ u.level=0 ∧
  1/(u.den:ℚ) ≤ (s.center-s.slope)^12/10^50
  deriving Decidable
def Run.short (u v : Run) (s : Slab) : Prop :=
  s.center=0 ∧ s.slope=1/32 ∧ u.level=0 ∧ v.level=69 ∧
  1/(u.den:ℚ) ≤ s.slope^12/10^50 ∧
  1/(v.den:ℚ) ≤ s.slope^12/10^50*(1/2^69)^12
  deriving Decidable

noncomputable section
variable {h x : ℝ} {s : Slab} {A : Panel} {u v : Run}

theorem Slab.label (hs : s.fit) (hx : |x|≤1) : ∃ L : Label,L.agrees s x := by
  have bound (p : P) : |univ p x| *(S:ℝ) ≤ wt p := by
    rw [univ,abs_div,abs_of_pos Sp,div_mul_cancel₀ _ Sp.ne']
    exact MidChord.Poly.bound p hx
  rcases hs with ⟨hb,hr,ht,hv⟩
  have hb' : (wt s.b:ℝ) ≤ 2000*S := by exact_mod_cast hb
  have hr' : 4*(wt (MidChord.Poly.plus s.ρ [-S]):ℝ) ≤ 3*S := by exact_mod_cast hr
  have ht' : 2*(wt s.β:ℝ) ≤ S := by exact_mod_cast ht
  have hv' : (wt s.V:ℝ) ≤ S := by exact_mod_cast hv
  have he : univ (MidChord.Poly.plus s.ρ [-S]) x = univ s.ρ x-1 := by
    rw [univ,univ,MidChord.Poly.ev_plus,ev,ev,mul_zero,add_zero,Int.cast_neg,←sub_eq_add_neg,
      sub_div,div_self Sp.ne']
  have hw := bound (MidChord.Poly.plus s.ρ [-S])
  rw [he] at hw
  have hu : |univ s.ρ x-1| ≤ 3/4 := le_of_mul_le_mul_right (by linarith only [hr',hw]) Sp
  have hg := abs_le.mp hu
  exact ⟨⟨univ s.b x,univ s.ρ x,univ s.β x,univ s.V x,le_of_mul_le_mul_right ((bound s.b).trans hb') Sp,by linarith only [hg.1],
    by linarith only [hg.2],le_of_mul_le_mul_right (by linarith only [ht',bound s.β]) Sp,
    le_of_mul_le_mul_right (by linarith only [hv',bound s.V]) Sp⟩,rfl,rfl,rfl,rfl⟩

def Edge.port (e : Edge) (x : ℝ) : Port := ⟨univ e.v x,univ e.a x,univ e.z x⟩

theorem edge_eq (z : ℚ) (n : ℤ) : (A.edge z n).port x=A.side x n := by
  unfold Panel.edge Edge.port Panel.side
  rw [port_eq,port_eq,port_eq]

def Chain (s : Slab) (e f : Edge) : Prop :=
  ∀ {L h x}, L.agrees s x → elevation s x=r h → |x|≤1 → 1/10^22 ≤ r h →
    Piece L h e.t f.t (e.port x) (f.port x)

theorem Chain.join {e f g k : Edge} (p : Chain s e f) (q : Chain s g k) (matchAt : f=g) :
    Chain s e k := by
  subst g
  intro L h x a b c d
  exact (p a b c d).join (q a b c d)

theorem Chain.localArc (g : A.good) (a : A.begins)
    (ok : ∀ {x}, |x|≤1 → 1/10^22 ≤ elevation s x → A.Bound s x) : Chain s A.start A.stop := by
  intro L h x ha he hx hh
  rw [Panel.start,Panel.stop,edge_eq,edge_eq]
  exact (Panel.sized g).cover he ha hx a (ok hx (he.symm ▸ hh))

theorem Chain.ordinary (g : A.good) (a : A.begins) (he : u.ordinary s)
    (ok : u.checkedAll s A) : Chain s A.start A.stop := by
  rcases he with ⟨hp,hc,hu,hr⟩
  have h₀ : u.radius=1 := by norm_num [Run.radius,hu,Full77.Pack.unit]
  have h₁ : 1/(u.den:ℝ) ≤ ((s.center:ℝ)-s.slope)^12/10^50 := by
    have hs := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hs
    exact hs
  apply Chain.localArc g a
  intro x hx _ j hj o
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (Rat.cast_nonneg.mpr hp.le : (0:ℝ)≤s.slope)
  have h₂ : (s.center:ℝ)-s.slope ≤ elevation s x := by unfold elevation;linarith only [hi]
  have h₃ : 0 ≤ (s.center:ℝ)-s.slope := sub_nonneg.mpr (Rat.cast_le.mpr hc)
  exact Run.direct ok (by rwa [h₀]) hj (h₁.trans (by gcongr)) o

theorem Chain.short (g : A.good) (a : A.begins) (he : u.short v s)
    (ok : u.checkedAll s A) (small : v.checkedAll s A) : Chain s A.start A.stop := by
  rcases he with ⟨hc,hp,hu,hv,hr,hd⟩
  have h₀ : u.radius=1 := by norm_num [Run.radius,hu,Full77.Pack.unit]
  have h₁ : v.radius=1/2^69 := by norm_num [Run.radius,hv,Full77.Pack.unit]
  have hr' : 1/(u.den:ℝ) ≤ (s.slope:ℝ)^12/10^50 := by
    have hs := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hs
    exact hs
  have hd' : 1/(v.den:ℝ) ≤ (s.slope:ℝ)^12/10^50*v.radius^12 := by
    rw [h₁]
    have hs := (Rat.cast_le (K:=ℝ)).mpr hd
    push_cast at hs
    exact hs
  apply Chain.localArc g a
  intro x hx hz j hj o
  have he' : v.radius≤x := by
    rw [elevation,hc,hp] at hz
    rw [h₁]
    norm_num at hz ⊢
    linarith only [hz]
  exact Run.relative ok small hc h₀ hr' hd' he' (abs_le.mp hx).2 hj o

end
end Whole77.Broad
