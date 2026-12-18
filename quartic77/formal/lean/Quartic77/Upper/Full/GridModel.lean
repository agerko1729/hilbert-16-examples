import Quartic77.Upper.Full.WidePack

/-! Integer operations on rounded bivariate models. -/
namespace Whole77.Bivariate
open MidChord.Poly
set_option autoImplicit false
def up (q d : ℤ) := q/d+1
theorem up_spec (q : ℤ) {d : ℤ} (hd : 0 < d) : q ≤ up q d*d := by
  have h := Int.ediv_mul_add_emod q d
  have he := Int.emod_lt_of_pos q hd
  unfold up
  linarith only [h,he]
theorem up_real (q : ℤ) {d : ℤ} (hd : 0 < d) : (q:ℝ) ≤ (up q d:ℝ)*d := by
  exact_mod_cast up_spec q hd

structure Grid (l : Layout) where
  code : ℤ
  len : ℕ
  mass : ℤ
  err : ℤ

namespace Grid
variable {l : Layout}
def size (a : Grid l) := a.mass+a.err
def lit (l : Layout) (v e : ℤ) : Grid l := ⟨v,1,|v|,e⟩
def trim (u : Grid l) : Grid l :=
  if u.len > l.cap ∧ 4*u.mass < l.B ∧ 2*|u.code| ≤ chunk (l.block*l.cap) then
    {u with len:=l.cap}
  else u
def plus (u v : Grid l) : Grid l :=
  ⟨u.code+v.code,max u.len v.len,u.mass+v.mass,u.err+v.err⟩
def neg (u : Grid l) : Grid l := {u with code:= -u.code}
def product (u v : Grid l) : Grid l :=
  let n := u.len+v.len
  let w := u.mass*v.mass
  if 4*w < l.B then
    trim ⟨fastRound l.block l.bits n (u.code*v.code), n, up w l.S+n*l.high,
     up (u.err*v.size+u.mass*v.err) l.S+up (2*w) (l.high*l.S)+n⟩
  else lit l 0 (up (u.size*v.size) l.S)
instance : Add (Grid l) := ⟨plus⟩
instance : Neg (Grid l) := ⟨neg⟩
instance : Sub (Grid l) := ⟨fun u v => u+ -v⟩
instance : Mul (Grid l) := ⟨product⟩
instance (n : ℕ) : OfNat (Grid l) n := ⟨lit l (l.S*n) 0⟩

def check (a : Grid l) (k : ℕ) (d : ℤ) : Prop :=
  k+1 < l.block ∧ 4*a.mass < l.B ∧ ((a.len:ℤ)*Full77.Pack.unit k+a.err)*d ≤ l.S ∧
    fastRound l.block k a.len a.code=0
  deriving Decidable

noncomputable section
structure Rep (t : At l) (u : Grid l) (x : ℂ) (p : P) : Prop where
  code : atZ p l.B=u.code
  length : p.length ≤ u.len
  mass : l.mass p 0 ≤ u.mass
  err : ‖(l.S:ℂ)*x-t.value p 0‖ ≤ u.err

def Fits (t : At l) (u : Grid l) (x : ℂ) : Prop := ∃ p,Rep t u x p

variable {t : At l} {u v : Grid l} {x y : ℂ} {p q : P}

theorem Rep.weight (h : Rep t u x p) : wt p ≤ u.mass := (l.mw _ _).trans h.mass
theorem Rep.nonneg (h : Rep t u x p) : 0 ≤ u.mass := (wt_nn _).trans h.weight
theorem Rep.value (h : Rep t u x p) : ‖t.value p 0‖ ≤ u.mass :=
  (t.small p 0).trans (Int.cast_le.mpr h.weight)
theorem Rep.bound (h : Rep t u x p) : ‖(l.S:ℂ)*x‖ ≤ u.size := by
  rw [size,Int.cast_add]
  linarith only [norm_sub_norm_le ((l.S:ℂ)*x) (t.value p 0),h.value,h.err]
theorem normS (l : Layout) : ‖(l.S:ℂ)‖ = (l.S:ℝ) := by rw [At.norm_int,abs_of_pos l.sp]

theorem Fits.lit {a b : ℤ} (h : ‖(l.S:ℂ)*x-a‖ ≤ (b:ℝ)) : Fits t (lit l a b) x := by
  refine ⟨[a],?_,le_rfl,?_,?_⟩
  · simp only [atZ,mul_zero,add_zero,Grid.lit]
  · simp only [Layout.mass,Layout.c0,mul_one,add_zero,Grid.lit,le_refl]
  · simpa only [At.value,At.one,mul_one,add_zero,Grid.lit] using h
theorem Fits.num (n : ℕ) : Fits t (Grid.lit l (l.S*(n:ℤ)) 0) (n:ℂ) :=
  Fits.lit (by simp only [Int.cast_mul,Int.cast_natCast,Int.cast_zero,sub_self,norm_zero,le_refl])

theorem Fits.add (h : Fits t u x) (g : Fits t v y) : Fits t (u+v) (x+y) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨MidChord.Poly.plus p q,?_,?_,(l.madd _ _ _).trans (add_le_add h.mass g.mass),?_⟩
  · have hv := ev_plus p q (l.B:ℝ)
    rw [atZ_ev,atZ_ev,atZ_ev,h.code,g.code] at hv
    change _=u.code+v.code
    exact_mod_cast hv
  · rw [len_plus];exact max_le_max h.length g.length
  · change ‖(l.S:ℂ)*(x+y)-_‖ ≤ (u.err+v.err:ℤ)
    rw [At.add,Int.cast_add,mul_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add h.err g.err)

theorem Fits.neg (h : Fits t u x) : Fits t (-u) (-x) := by
  obtain ⟨p,h⟩ := h
  refine ⟨scale (-1) p,?_,?_,?_,?_⟩
  · have hv := ev_scale (-1) p (l.B:ℝ)
    rw [atZ_ev,atZ_ev,h.code,Int.cast_neg,Int.cast_one,neg_one_mul] at hv
    change _= -u.code
    exact_mod_cast hv
  · rw [len_scale];exact h.length
  · rw [l.mscale,abs_neg,abs_one,one_mul];exact h.mass
  · rw [At.scaled,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,neg_sub_neg,norm_sub_rev];exact h.err
theorem Fits.sub (h : Fits t u x) (g : Fits t v y) : Fits t (u-v) (x-y) := by
  rw [sub_eq_add_neg x y];exact h.add g.neg
theorem Fits.trim (h : Fits t u x) : Fits t u.trim x := by
  unfold Grid.trim
  split_ifs with hc
  · obtain ⟨p,h⟩ := h
    have hw : 4*wt p < l.B := (mul_le_mul_of_nonneg_left h.weight (by norm_num)).trans_lt hc.2.1
    rw [chunk_eq] at hc
    obtain ⟨_,hm,hz⟩ := Full77.Pack.trim l.block l.cap p hw (by
      change 2*|atZ p l.B| ≤ _;rw [h.code];exact hc.2.2)
    obtain ⟨he,ha⟩ := t.cut p l.cap 0 hm
    exact ⟨p.take l.cap,hz.trans h.code,by rw [List.length_take];exact min_le_left _ _,ha.trans h.mass,
      by rw [he];exact h.err⟩
  · exact h

theorem Fits.check (h : Fits t u x) {k : ℕ} {d : ℤ} (hc : u.check k d) (hd : 0 < d) :
    ‖x‖ ≤ 1/(d:ℝ) := by
  obtain ⟨p,h⟩ := h
  have hw : 4*wt p < l.B := (mul_le_mul_of_nonneg_left h.weight (by norm_num)).trans_lt hc.2.1
  have ht := Full77.Pack.round_zero l.block k u.len p hc.1 hw h.length
    (show Full77.Pack.round l.block k u.len (atZ p l.B)=0 by rw [h.code,←fast_eq];exact hc.2.2.2)
  have hv : wt p ≤ (u.len:ℤ)*Full77.Pack.unit k := ht.trans (mul_le_mul_of_nonneg_left
    (by have hh := Full77.Pack.unit_pos k;omega) (by positivity))
  have hz : (wt p+u.err)*d ≤ l.S :=
    (mul_le_mul_of_nonneg_right (add_le_add_left hv _) hd.le).trans hc.2.2.1
  have hr : ((wt p:ℝ)+(u.err:ℝ))*(d:ℝ) ≤ l.S := by exact_mod_cast hz
  have ha : (l.S:ℝ)*‖x‖ ≤ (wt p:ℝ)+u.err := by
    rw [←normS l,←norm_mul]
    linarith only [norm_sub_norm_le ((l.S:ℂ)*x) (t.value p 0),t.small p 0,h.err]
  apply (le_div_iff₀ (Int.cast_pos.mpr hd)).mpr
  apply le_of_mul_le_mul_left _ l.sr
  linarith only [hr,mul_le_mul_of_nonneg_right ha (Int.cast_nonneg hd.le : (0:ℝ) ≤ d)]

end
end Grid
end Whole77.Bivariate
