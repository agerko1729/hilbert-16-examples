import Quartic75.Medium.MCModel

/-! # Size and encoding of integer polynomials -/
namespace MidChord.Poly
set_option autoImplicit false
variable (p q : P)

lemma wt_cons (c : ℤ) (p : P) : wt (c::p) = |c| + wt p := by
  simp only [wt,Int.natCast_natAbs]

lemma wt_nn : 0 ≤ wt p := by
  induction p with
  | nil => simp only [wt,le_refl]
  | cons c p ih => rw [wt_cons]; exact add_nonneg (abs_nonneg c) ih

lemma wt_plus : wt (plus p q) ≤ wt p + wt q := by
  induction p generalizing q with
  | nil => simp [wt,plus]
  | cons c p ih =>
    cases q with
    | nil => simp [wt,plus]
    | cons d q =>
      simp only [plus,wt_cons]
      linarith only [abs_add_le c d, ih q]

lemma wt_scale (a : ℤ) : wt (scale a p) = |a| * wt p := by
  induction p with
  | nil => simp [scale,wt]
  | cons c p ih => rw [scale,wt_cons,wt_cons,abs_mul,ih,mul_add]

theorem wt_times : wt (times p q) ≤ wt p * wt q := by
  induction p with
  | nil => simp [times,wt]
  | cons c p ih =>
    rw [times]
    refine (wt_plus _ _).trans ?_
    rw [wt_scale,wt_cons,wt_cons,abs_zero,zero_add,add_mul]
    exact add_le_add_right ih _

lemma len_plus : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons c p ih =>
    cases q with
    | nil => simp [plus]
    | cons d q => rw [plus,List.length_cons,ih,List.length_cons,List.length_cons]; omega

lemma len_scale (a : ℤ) : (scale a p).length = p.length := by
  induction p with
  | nil => simp [scale]
  | cons c p ih => rw [scale,List.length_cons,List.length_cons,ih]

def prodLen (l r : ℕ) := if l = 0 then 0 else l + (r - 1)

theorem len_times : (times p q).length = prodLen p.length q.length := by
  induction p with
  | nil => simp [times,prodLen]
  | cons c p ih =>
    rw [times,len_plus,len_scale,List.length_cons,ih,List.length_cons]
    suffices hs : ∀ m n : ℕ, max n (prodLen m n + 1) = prodLen (m+1) n from hs _ _
    clear ih
    intro m n
    have hm : m+1 ≠ 0 := by omega
    by_cases h : m = 0
    · subst m
      simp only [prodLen, if_true, if_neg hm, zero_add]
      by_cases he : n ≤ 1
      · rw [max_eq_right he]; omega
      · rw [max_eq_left (by omega : 1 ≤ n)]; omega
    · simp only [prodLen, if_neg h, if_neg hm]
      rw [max_eq_right (by omega : n ≤ m+(n-1)+1)]
      omega

theorem code_times (B : ℤ) : atZ (times p q) B = atZ p B * atZ q B := by
  have h := ev_times p q (B:ℝ)
  rw [atZ_ev,atZ_ev,atZ_ev] at h
  exact_mod_cast h

def digits (H : ℤ) : ℕ → ℤ → P
  | 0, _ => []
  | n+1, u => ((u+H)%(2*H)-H) :: digits H n ((u+H)/(2*H))

private lemma decode {H u z : ℤ} (hu : |u| < H) :
    ((u + 2*H*z + H) % (2*H) - H = u) ∧ (u + 2*H*z + H) / (2*H) = z := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  have hd : 0 < 2*H := by omega
  have ha : 0 ≤ u+H := by omega
  have hb : u+H < 2*H := by omega
  have he : (u + 2*H*z + H) % (2*H) = u+H := by
    rw [show u+2*H*z+H=(u+H)+2*H*z by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt ha hb]
  refine ⟨by rw [he,add_sub_cancel_right],?_⟩
  have hk := Int.ediv_mul_add_emod (u+2*H*z+H) (2*H)
  rw [he] at hk
  apply mul_right_cancel₀ hd.ne'
  linarith only [hk]

theorem code_digits {H : ℤ} (hu : wt p < H) :
    digits H p.length (atZ p (2*H)) = p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [wt_cons] at hu
    have h : |c| < H := by linarith only [hu,wt_nn p]
    have hc := decode (z:=atZ p (2*H)) h
    rw [List.length_cons,atZ,digits,hc.1,hc.2,ih (by linarith only [hu, abs_nonneg c])]

def packH : ℤ := 2^2499
def packed (p q : P) : P :=
  if wt p * wt q < packH then
    digits packH (prodLen p.length q.length) (atZ p (2*packH) * atZ q (2*packH))
  else times p q

theorem packed_eq : packed p q = times p q := by
  unfold packed
  split
  · rename_i hm
    rw [← len_times,← code_times, code_digits _ ((wt_times p q).trans_lt hm)]
  · rfl

namespace Model

def fast (a b : Model) : Model :=
  ⟨down S (packed a.p b.p), a.drift b / S + 1 + prodLen a.p.length b.p.length⟩

theorem fast_eq (a b : Model) : fast a b = a*b := by
  rw [fast,packed_eq,← len_times]
  rfl

end Model
end MidChord.Poly
