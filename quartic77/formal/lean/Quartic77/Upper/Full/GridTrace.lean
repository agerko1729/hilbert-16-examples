import Quartic77.Upper.Full.BroadGlue
import Quartic77.Upper.Full.GridSize

/-! Interpretation of angular polynomial tables on physical angle intervals. -/
namespace Whole77.Broad
open Set Quartic77.Fixed
open Full77.Level (Rows val dx atT S Sp)
open MidChord.Poly (ev)
set_option autoImplicit false

def Panel.begins (P : Panel) : Prop :=
  P.hi < 0 ∨ 0 < P.lo ∨ P.center=0 ∧ Bivariate.compact (atT P.v 0) = [S]
  deriving Decidable

noncomputable section
theorem univ_compact (p : MidChord.Poly.P) (x : ℝ) : univ (Bivariate.compact p) x=univ p x := by
  have hh := Bivariate.row_compact p (x:ℂ)
  rw [Bivariate.row_cast,Bivariate.row_cast] at hh
  unfold univ
  rw [Complex.ofReal_injective hh]
theorem port_eq (p : Rows) (t : ℤ) (x : ℝ) : val p t x=univ (Bivariate.compact (atT p t)) x := by
  rw [univ_compact,Full77.Level.val_at];rfl

def Label.agrees (L : Label) (s : Slab) (x : ℝ) :=
  L.b=univ s.b x ∧ L.ρ=univ s.ρ x ∧ L.β=univ s.β x ∧ L.V=univ s.V x

namespace Panel
variable (P : Panel) (x : ℝ)

def j (t : ℝ) := (t-(P.center:ℝ))/(P.scale:ℝ)
def path (v : Rows) : Trace :=
  ⟨fun t => val v (P.j t) x,fun t => ((1/P.scale:ℚ):ℝ)*val (dx v) (P.j t) x⟩
def walk : Proposal := ⟨P.path x P.v,P.path x P.a,P.path x P.z⟩
def side (i : ℤ) : Port := ⟨val P.v i x,val P.a i x,val P.z i x⟩
theorem path_ok (v : Rows) : (P.path x v).OK P.lo P.hi := by
  have hd (t : ℝ) : HasDerivAt (P.path x v).val ((P.path x v).speed t) t := by
    have hh : HasDerivAt P.j (1/(P.scale:ℝ)) t :=
      ((hasDerivAt_id' t).sub_const _).div_const _
    apply ((Full77.Level.val_dx v (P.j t) x).comp t hh).congr_deriv
    change _=((1/P.scale:ℚ):ℝ)*_
    rw [Rat.cast_div,Rat.cast_one,mul_comm]
  exact ⟨fun t _ => (hd t).continuousAt.continuousWithinAt,fun t _ => (hd t).hasDerivWithinAt⟩

variable {P} (hp : P.Sized)
include hp
theorem Sized.left_inverse (i : ℝ) : P.j (P.t i)=i := by
  rw [j,t,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.positive.ne']
theorem Sized.right_inverse (i : ℝ) : P.t (P.j i)=i := by
  rw [t,j,mul_div_cancel₀ _ hp.positive.ne']
  ring
theorem Sized.restricted {i : ℝ} (hi : i∈Icc (P.lo:ℝ) P.hi) : |P.j i| ≤ 1 := by
  have he := P.ends
  unfold t at he
  rw [j,abs_le,le_div_iff₀ hp.positive,div_le_iff₀ hp.positive]
  constructor <;> linarith only [he.1,he.2,hi.1,hi.2]
theorem Sized.ports (i : ℤ) : (P.walk x).port (P.t i)=P.side x i := by
  unfold walk path side Proposal.port
  simp only [hp.left_inverse]

omit hp in
theorem begins_eq (ha : P.begins) (ht : 0∈Icc (P.lo:ℝ) P.hi) : (P.walk x).v.val 0 = 1 := by
  rcases ha with hg|hg|⟨hc,he⟩
  · have hh : (P.hi:ℝ)<0 := by exact_mod_cast hg
    exact (hh.not_ge ht.2).elim
  · have hh : (0:ℝ)<P.lo := Rat.cast_pos.mpr hg
    exact (hh.not_ge ht.1).elim
  · have hj : P.j 0=(0:ℤ) := by rw [j,hc,Rat.cast_zero,sub_self,zero_div,Int.cast_zero]
    change val P.v (P.j 0) x=1
    rw [hj,port_eq,he,univ,ev,ev,mul_zero,add_zero,div_self Sp.ne']

variable {x} {s : Slab} {h : ℝ} {L : Label}
theorem Sized.at_point (hh : elevation s x=r h) (hl : L.agrees s x) (i : ℝ) :
    (real (P.j i) x).point s P =
      ⟨k h,i,r h,(P.walk x).v.val i,(P.walk x).v.speed i,(P.walk x).a.val i,(P.walk x).a.speed i,
        L.b,L.V,L.ρ,L.β,(P.walk x).z.speed i⟩ := by
  have hk : {(coeff 0) with scale:=1-elevation s x}=k h := by rw [hh];rfl
  have he : (P.center:ℝ)+P.scale*P.j i=i := hp.right_inverse i
  change ({ keys := {(coeff 0) with scale:=1-elevation s x},t := (P.center:ℝ)+P.scale*P.j i,
            elev := elevation s x, v := (P.walk x).v.val i, vd := (P.walk x).v.speed i,
            A := (P.walk x).a.val i, Ad := (P.walk x).a.speed i, Hd := (P.walk x).z.speed i,
            b := val (column s.b) (P.j i) x, V := val (column s.V) (P.j i) x,
            ro := val (column s.ρ) (P.j i) x,beta := val (column s.β) (P.j i) x } : Point ℝ) = _
  rw [hk,he,hh,column_eq,column_eq,column_eq,column_eq,←hl.1,←hl.2.1,←hl.2.2.1,←hl.2.2.2]

def Bound (P : Panel) (s : Slab) (x : ℝ) : Prop :=
  ∀ j, |j|≤1 → ∀ o, |answer s P o j x| ≤ elevation s x^12/10^50

theorem Sized.cover (hh : elevation s x=r h) (hl : L.agrees s x) (hx : |x|≤1)
    (hb : P.begins) (hr : P.Bound s x) :
    Piece L h P.lo P.hi (P.side x (-1)) (P.side x 1) := by
  refine ⟨P.walk x,⟨Rat.cast_lt.mpr hp.valid,P.path_ok x _,P.path_ok x _,P.path_ok x _,begins_eq x hb,?_⟩,?_,?_⟩
  · intro i hi
    have hj := hp.restricted hi
    have hs := hp.normal hj hx
    rw [hp.right_inverse] at hs
    have h₀ (o : Op) := hr (P.j i) hj o
    unfold answer at h₀
    rw [hp.at_point hh hl,hh] at h₀
    refine ⟨hs,?_,?_,?_,?_,h₀ .turn,h₀ .guide,h₀ .score⟩
    · simpa only [Rat.cast_ofNat] using hp.speed hp.vd hj hx
    · have ha := (val_size P.a hj hx).trans (Rat.cast_le.mpr hp.a)
      simpa only [Rat.cast_pow,Rat.cast_ofNat] using ha
    · simpa only [Rat.cast_pow,Rat.cast_ofNat] using hp.speed hp.ad hj hx
    · simpa only [Rat.cast_pow,Rat.cast_ofNat] using hp.speed hp.hd hj hx
  · simpa only [Int.cast_neg,Int.cast_one,P.ends.1] using hp.ports x (-1)
  · simpa only [Int.cast_one,P.ends.2] using hp.ports x 1

end Panel
end
end Whole77.Broad
