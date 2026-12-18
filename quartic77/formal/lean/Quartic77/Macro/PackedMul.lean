import Quartic77.Macro.PackedBase

/-! # Error in a product followed by rounding and optional truncation -/
namespace Low77.Packed.Model
open Full77
open MidChord.Poly hiding S Sp S_pos
noncomputable section
set_option autoImplicit false

private theorem upper_real (v : ℤ) : (v:ℝ) / S ≤ upper v := by
  rw [upper,Int.cast_add,Int.cast_one]
  linarith only [(abs_le.mp (round_one v S Sp)).2]

private theorem upper_int (v : ℤ) : v ≤ upper v*S := by
  exact_mod_cast (div_le_iff₀ Sr).mp (upper_real v)

private theorem half_le : S/2 ≤ S := by
  have hp := Sp
  omega

private theorem digit (c : ℤ) : |(c:ℝ) / S - (Pack.digit bits c:ℤ)| ≤ 1 := by
  have he : |c - Pack.digit bits c * S| ≤ S := (Pack.digit_error bits c).trans half_le
  have hr : |(c:ℝ) - (Pack.digit bits c:ℝ) * S| ≤ (S:ℝ) := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ Sr
  rw [one_mul,← abs_of_pos Sr,← abs_mul,abs_of_pos Sr,sub_mul,div_mul_cancel₀ _ Sr.ne']
  exact hr

private theorem rounded (p : P) {t : ℝ} (ht : |t| ≤ 1) :
    |ev p t / S - ev (Pack.rounded bits p) t| ≤ p.length := by
  induction p with
  | nil => simp [ev,Pack.rounded]
  | cons c p ih =>
    change |ev (c::p) t / S - ev (Pack.digit bits c :: Pack.rounded bits p) t| ≤ (c::p).length
    rw [ev,ev,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show ((c:ℝ) + t*ev p t)/S - ((Pack.digit bits c:ℝ) + t*ev (Pack.rounded bits p) t) =
      t*(ev p t/S-ev (Pack.rounded bits p) t) + ((c:ℝ)/S-Pack.digit bits c) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (digit c))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

private theorem mass_rounded (p : P) {w : ℤ} {n : ℕ}
    (hw : wt p ≤ w) (hn : p.length ≤ n) :
    wt (Pack.rounded bits p) ≤ upper w + n := by
  apply le_of_mul_le_mul_right _ Sp
  rw [add_mul]
  have hf : (p.length:ℤ)*(S/2) ≤ (n:ℤ)*S :=
    (mul_le_mul_of_nonneg_left half_le (Int.natCast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) Sp.le)
  exact (Pack.wt_rounded bits p).trans (add_le_add (hw.trans (upper_int w)) hf)

variable {a b : Model} {x y t : ℝ} {p q : P}

private theorem drift_le (h : Rep t a x p) (g : Rep t b y q) (ht : |t| ≤ 1) :
    |(S:ℝ)*(x*y)-ev (times p q) t / S| ≤ upper (a.err*b.size + a.mass*b.err) := by
  apply le_trans _ (upper_real _)
  have he : (0:ℝ) ≤ a.err := (abs_nonneg _).trans h.err
  have hm : (0:ℝ) ≤ a.mass := by exact_mod_cast h.mass_nn
  have h1 : |((S:ℝ)*x-ev p t)*(S*y)| ≤ (a.err:ℝ)*b.size := by
    rw [abs_mul]; exact mul_le_mul h.err (g.size ht) (abs_nonneg _) he
  have h2 : |ev p t*((S:ℝ)*y-ev q t)| ≤ (a.mass:ℝ)*b.err := by
    rw [abs_mul]
    exact mul_le_mul ((bound p ht).trans (Int.cast_le.mpr h.mass)) g.err (abs_nonneg _) hm
  apply (le_div_iff₀ Sr).mpr
  rw [← abs_of_pos Sr,← abs_mul,abs_of_pos Sr,sub_mul,div_mul_cancel₀ _ Sr.ne',ev_times,
    show (S:ℝ)*(x*y)*S-ev p t*ev q t =
      (S*x-ev p t)*(S*y)+ev p t*(S*y-ev q t) by ring,Int.cast_add,Int.cast_mul,Int.cast_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem Fits.mul (ha : Fits t a x) (hb : Fits t b y) (ht : |t| ≤ 1) :
    Fits t (a*b) (x*y) := by
  obtain ⟨p,h⟩ := ha
  obtain ⟨q,g⟩ := hb
  change Fits t (product a b) (x*y)
  unfold product
  dsimp only
  split_ifs with hw
  · apply Fits.trim
    have hm := (wt_times p q).trans (mul_le_mul h.mass g.mass (wt_nn q) h.mass_nn)
    have hs : 4*wt (times p q) < Pack.unit slots :=
      (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_lt hw
    have hn : (times p q).length ≤ a.len+b.len := by
      have hp := h.len
      have hq := g.len
      rw [len_times]
      unfold prodLen
      split_ifs <;> omega
    refine ⟨Pack.rounded bits (times p q),?_,?_,mass_rounded _ hm hn,?_⟩
    · have hc := Pack.round_eq_pad slots bits (a.len+b.len) (times p q) (by decide) hs hn
      change Pack.round _ _ _ (atZ (times p q) B) = _ at hc
      rw [code_times,h.code,g.code] at hc
      exact hc.symm
    · rw [Pack.length_rounded]; exact hn
    · change |(S:ℝ)*(x*y)-_| ≤ ↑(upper (a.err*b.size+a.mass*b.err)+((a.len+b.len:ℕ):ℤ))
      rw [Int.cast_add,Int.cast_natCast]
      exact (abs_sub_le _ (ev (times p q) t/S) _).trans
        (add_le_add (drift_le h g ht) ((rounded (times p q) ht).trans (by exact_mod_cast hn)))
  · apply Fits.literal
    rw [Int.cast_zero,sub_zero]
    apply le_trans _ (upper_real _)
    apply (le_div_iff₀ Sr).mpr
    rw [← abs_of_pos Sr,← abs_mul,abs_of_pos Sr,
      show (S:ℝ)*(x*y)*S=(S*x)*(S*y) by ring,abs_mul,Int.cast_mul]
    exact mul_le_mul (h.size ht) (g.size ht) (abs_nonneg _) ((abs_nonneg _).trans (h.size ht))

end
end Low77.Packed.Model
