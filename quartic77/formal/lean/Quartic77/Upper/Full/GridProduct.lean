import Quartic77.Upper.Full.GridModel

/-! Soundness of rounded products, including wraparound and trimming. -/
namespace Whole77.Bivariate.Grid
open MidChord.Poly
noncomputable section
set_option autoImplicit false

variable {l : Layout} {t : At l} {u v : Grid l} {x y : ℂ} {p q : P}

private theorem propagated (h : Rep t u x p) (g : Rep t v y q) :
    ‖((l.S:ℂ)*x)*(l.S*y)-t.value p 0*t.value q 0‖ ≤ (up (u.err*v.size+u.mass*v.err) l.S:ℝ)*l.S := by
  refine le_trans ?_ (up_real _ l.sp)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
  rw [show ((l.S:ℂ)*x)*(l.S*y)-t.value p 0*t.value q 0 =
    ((l.S:ℂ)*x-t.value p 0)*(l.S*y)+t.value p 0*((l.S:ℂ)*y-t.value q 0) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul (t.value p 0)]
  exact add_le_add (mul_le_mul h.err g.bound (norm_nonneg _) ((norm_nonneg _).trans h.err))
    (mul_le_mul h.value g.err (norm_nonneg _) ((norm_nonneg _).trans h.value))

private theorem wrapped (h : Rep t u x p) (g : Rep t v y q) :
    ‖t.value p 0*t.value q 0-t.value (times p q) 0‖ ≤ (up (2*(u.mass*v.mass)) (l.high*l.S):ℝ)*l.S := by
  apply le_of_mul_le_mul_right _ l.hr
  rw [norm_sub_rev]
  have ha := t.mul_error p q 0 0
  rw [zero_add] at ha
  have hb : (l.mass p 0:ℝ)*(l.mass q 0:ℝ) ≤ (u.mass:ℝ)*(v.mass:ℝ) := by
    exact_mod_cast mul_le_mul h.mass g.mass (l.mp q 0) h.nonneg
  have hc := up_real (2*(u.mass*v.mass)) (mul_pos l.hp l.sp)
  simp only [Int.cast_mul,Int.cast_ofNat] at hc
  linarith only [ha,hb,hc]

private theorem full_error (h : Rep t u x p) (g : Rep t v y q)
    {n : ℕ} (hn : (times p q).length ≤ n) :
    ‖(l.S:ℂ)*(x*y)-t.value (Full77.Pack.rounded l.bits (times p q)) 0‖ ≤
      ((up (u.err*v.size+u.mass*v.err) l.S+up (2*(u.mass*v.mass)) (l.high*l.S)+n:ℤ):ℝ) := by
  apply le_of_mul_le_mul_right _ l.sr
  have ha : ‖(l.S:ℂ)*(x*y)-t.value (Full77.Pack.rounded l.bits (times p q)) 0‖*(l.S:ℝ) =
      ‖((l.S:ℂ)*x)*(l.S*y)-(l.S:ℂ)*t.value (Full77.Pack.rounded l.bits (times p q)) 0‖ := by
    rw [←normS l,←norm_mul];congr 1;ring
  rw [ha,Int.cast_add,Int.cast_add,Int.cast_natCast,add_mul,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t.value (times p q) 0) _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (t.value p 0*t.value q 0) _).trans
      (add_le_add (propagated h g) (wrapped h g))
  · exact (t.rounded _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) l.sr.le)

theorem Fits.mul (hf : Fits t u x) (hg : Fits t v y) : Fits t (u*v) (x*y) := by
  obtain ⟨p,h⟩ := hf
  obtain ⟨q,g⟩ := hg
  change Fits t (product u v) (x*y)
  unfold product
  dsimp only
  split_ifs with hw
  · apply Fits.trim
    have hm : l.mass (times p q) 0 ≤ u.mass*v.mass :=
      (l.mtimes p q 0 0).trans (mul_le_mul h.mass g.mass (l.mp q 0) h.nonneg)
    have hs : 4*wt (times p q) < l.B :=
      (mul_le_mul_of_nonneg_left ((l.mw _ _).trans hm) (by norm_num)).trans_lt hw
    have hn : (times p q).length ≤ u.len+v.len := by
      have hp := h.length
      have hq := g.length
      rw [len_times]
      unfold prodLen
      split_ifs <;> omega
    have hb : l.bits+1 < l.block := by unfold Layout.block;omega
    refine ⟨Full77.Pack.rounded l.bits (times p q),?_,?_,?_,full_error h g hn⟩
    · have hd := ev_times p q (l.B:ℝ)
      rw [atZ_ev,atZ_ev,atZ_ev,h.code,g.code] at hd
      have he : atZ (times p q) l.B=u.code*v.code := by exact_mod_cast hd
      change _ = fastRound _ _ _ _
      rw [fast_eq,←he]
      exact (Full77.Pack.round_eq_pad _ _ _ _ hb hs hn).symm
    · rw [Full77.Pack.length_rounded];exact hn
    · apply le_of_mul_le_mul_right _ l.sp
      have hz : ((times p q).length:ℤ) ≤ (u.len+v.len:ℕ) := Int.ofNat_le.mpr hn
      change _ ≤ (up (u.mass*v.mass) l.S+ (u.len+v.len:ℕ)*l.high)*l.S
      rw [add_mul]
      exact (l.mround _ _).trans (add_le_add (hm.trans (up_spec _ l.sp))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz l.hp.le) l.sp.le))
  · apply Fits.lit
    rw [Int.cast_zero,sub_zero]
    apply le_of_mul_le_mul_right _ l.sr
    refine le_trans ?_ (up_real _ l.sp)
    rw [← normS l,←norm_mul,show (l.S:ℂ)*(x*y)*l.S=((l.S:ℂ)*x)*(l.S*y) by ring,norm_mul,Int.cast_mul]
    exact mul_le_mul h.bound g.bound (norm_nonneg _) ((norm_nonneg _).trans h.bound)

end
end Whole77.Bivariate.Grid
