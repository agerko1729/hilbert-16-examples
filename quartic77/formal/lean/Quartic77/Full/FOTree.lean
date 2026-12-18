import Quartic77.Full.FORealData

namespace Full77
noncomputable section
open Quartic77.Fixed Set Function
set_option autoImplicit false

namespace CertReal

namespace Box
variable {P : Box} {j : ℝ}

def Ordered (P : Box) := -1 ≤ P.lo ∧ P.lo ≤ P.hi ∧ P.hi ≤ 1
theorem Ordered.i_mem (hp : P.Ordered) : P.i ∈ wide := by
  unfold i wide
  constructor <;> linarith only [hp.1,hp.2.1,hp.2.2]

theorem t_left (P : Box) : P.t (-1) = P.lo := by unfold t i;ring
theorem t_right (P : Box) : P.t 1 = P.hi := by unfold t i;ring
theorem t_der (P : Box) (j : ℝ) : HasDerivAt P.t P.i j :=
  (hasDerivAt_const_mul P.i).const_add ((P.lo+P.hi)/2)

theorem Ordered.t_mem (hp : P.Ordered) (hj : j ∈ span) : P.t j ∈ span := by
  have hh : Monotone P.t := by
    intro x y hxy
    exact add_le_add_right (mul_le_mul_of_nonneg_left hxy hp.i_mem.1) _
  have h₁ := hh hj.1
  have h₂ := hh hj.2
  rw [t_left] at h₁
  rw [t_right] at h₂
  exact ⟨hp.1.trans h₁,h₂.trans hp.2.2⟩
end Box

inductive Tree where
  | leaf (P : Box)
  | both (T S : Tree)

namespace Tree
def first : Tree → Box
  | .leaf P => P
  | .both T _ => T.first
def last : Tree → Box
  | .leaf P => P
  | .both _ T => T.last
def size : Tree → ℕ
  | .leaf _ => 1
  | .both T S => T.size + S.size
def Has : Tree → Box → Prop
  | .leaf P, Q => Q=P
  | .both T S, Q => T.Has Q ∨ S.Has Q
def Rel : Tree → (Box → Box → Prop) → Prop
  | .leaf _, _ => True
  | .both T S, r => T.Rel r ∧ S.Rel r ∧ r T.last S.first
def score : Tree → ℝ → ℝ
  | .leaf P, w => P.F 1 w-P.F (-1) w
  | .both T S, w => T.score w+S.score w

theorem size_pos (T : Tree) : 0 < T.size := by
  induction T with
  | leaf _ => exact Nat.zero_lt_one
  | both _ _ ih _ => exact Nat.add_pos_left ih _

theorem has_first (T : Tree) : T.Has T.first := by
  induction T with
  | leaf _ => rfl
  | both _ _ ih _ => exact Or.inl ih
theorem has_last (T : Tree) : T.Has T.last := by
  induction T with
  | leaf _ => rfl
  | both _ _ _ ih => exact Or.inr ih

variable {f : Box → ℝ → ℝ} {r : Box → Box → Prop} {C : ℝ} {T : Tree}

private theorem osc_aux (hr : T.Rel r) (hn : 0 ≤ C)
    (hf : ∀ P, T.Has P → ∀ x ∈ span, ∀ y ∈ span, |f P x-f P y| ≤ C)
    (hj : ∀ P Q, T.Has P → T.Has Q → r P Q → |f P 1-f Q (-1)| ≤ C) :
    ∀ P Q, T.Has P → T.Has Q → ∀ x ∈ span, ∀ y ∈ span,
      |f P x-f Q y| ≤ (2*(T.size:ℝ)-1)*C := by
  induction T with
  | leaf A =>
    intro P Q hP hQ x hx y hy
    change P=A at hP; change Q=A at hQ
    subst P; subst Q
    simpa only [size,Nat.cast_one,mul_one,show (2:ℝ)-1=1 by norm_num,one_mul] using hf _ rfl x hx y hy
  | both A B it iu =>
    have hl := it hr.1 (fun P hP => hf P (Or.inl hP)) (fun P Q hP hQ => hj P Q (Or.inl hP) (Or.inl hQ))
    have hu := iu hr.2.1 (fun P hP => hf P (Or.inr hP)) (fun P Q hP hQ => hj P Q (Or.inr hP) (Or.inr hQ))
    have hm := hj A.last B.first (Or.inl A.has_last) (Or.inr B.has_first) hr.2.2
    have he (P Q : Box) (hP : A.Has P) (hQ : B.Has Q) (x : ℝ) (hx : x∈span) (y : ℝ) (hy : y∈span) :
        |f P x-f Q y| ≤ (2*((A.size:ℝ)+B.size)-1)*C := by
      have h₁ := hl P A.last hP A.has_last x hx 1 (by norm_num [span])
      have h₂ := hu B.first Q B.has_first hQ (-1) (by norm_num [span]) y hy
      linarith only [h₁,h₂,hm,abs_sub_le (f P x) (f A.last 1) (f Q y),
        abs_sub_le (f A.last 1) (f B.first (-1)) (f Q y)]
    intro P Q hP hQ x hx y hy
    simp only [size,Nat.cast_add]
    rcases hP with hP|hP <;> rcases hQ with hQ|hQ
    · linarith only [hl P Q hP hQ x hx y hy,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B.size) hn]
    · exact he _ _ hP hQ x hx y hy
    · rw [abs_sub_comm]; exact he _ _ hQ hP y hy x hx
    · linarith only [hu P Q hP hQ x hx y hy,mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.size) hn]

theorem osc (hr : T.Rel r) (hn : 0 ≤ C)
    (hf : ∀ P, T.Has P → ∀ x ∈ span, ∀ y ∈ span, |f P x-f P y| ≤ C)
    (hj : ∀ P Q, T.Has P → T.Has Q → r P Q → |f P 1-f Q (-1)| ≤ C)
    {P Q : Box} {x y : ℝ} (hP : T.Has P) (hQ : T.Has Q) (hx : x ∈ span) (hy : y ∈ span) :
    |f P x-f Q y| ≤ 2*(T.size:ℝ)*C := by
  linarith only [osc_aux hr hn hf hj P Q hP hQ x hx y hy,hn]

end Tree
end CertReal

end
end Full77
