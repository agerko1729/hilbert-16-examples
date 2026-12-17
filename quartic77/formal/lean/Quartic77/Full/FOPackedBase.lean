import Quartic77.Full.FOPackedModel

/-! # The scale, additive operations and small-residual check -/
namespace Full77.Packed.Model
open MidChord.Poly hiding S Sp S_pos
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 625

theorem Sp : 0 < S := Pack.unit_pos _
theorem Sr : (0:ℝ) < S := Int.cast_pos.mpr Sp

variable {a b : Model} {x y t : ℝ} {p q : P}

theorem Rep.mass_nn (h : Rep t a x p) : 0 ≤ a.mass := (wt_nn p).trans h.mass
theorem Rep.err_nn (h : Rep t a x p) : 0 ≤ a.err :=
  by exact_mod_cast (show (0:ℝ) ≤ a.err from (abs_nonneg _).trans h.err)

theorem Rep.size (h : Rep t a x p) (ht : |t| ≤ 1) : |(S:ℝ)*x| ≤ a.size := by
  have hb := (bound p ht).trans (Int.cast_le.mpr h.mass)
  rw [Model.size,Int.cast_add]
  linarith only [h.err,hb,abs_sub_abs_le_abs_sub ((S:ℝ)*x) (ev p t)]

theorem Fits.literal {v e : ℤ} (h : |(S:ℝ)*y-v| ≤ (e:ℝ)) : Fits t (literal v e) y := by
  refine ⟨[v],?_,le_rfl,?_,?_⟩
  · simp only [atZ,Model.literal,mul_zero,add_zero]
  · rw [wt_cons]; exact le_of_eq (add_zero _)
  · simpa only [ev,mul_zero,add_zero,Model.literal] using h

theorem Fits.const (z : ℤ) : Fits t (Model.const z) z :=
  Fits.literal (by simp only [Int.cast_mul,sub_self,abs_zero,Int.cast_zero,le_refl])

theorem Fits.num (n : ℕ) : Fits t (Model.const (n:ℤ)) (n:ℝ) := by
  simpa only [Int.cast_natCast] using Fits.const (t:=t) (n:ℤ)

theorem Fits.var : Fits t Model.var t := by
  refine ⟨[0,S],?_,le_rfl,?_,?_⟩
  · simp only [atZ,Model.var,mul_zero,add_zero,zero_add]
  · rw [wt_cons,wt_cons,abs_zero,zero_add,abs_of_pos Sp]; exact le_of_eq (add_zero _)
  · simp only [Model.var,ev,Int.cast_zero,zero_mul,add_zero,zero_add,mul_comm t,sub_self,abs_zero,le_refl]

theorem Fits.add (h : Fits t a x) (g : Fits t b y) : Fits t (a+b) (x+y) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,g⟩ := g
  refine ⟨MidChord.Poly.plus p q,?_,?_,(wt_plus p q).trans (add_le_add h.mass g.mass),?_⟩
  · have hv := ev_plus p q (B:ℝ)
    rw [atZ_ev,atZ_ev,atZ_ev,h.code,g.code] at hv
    change _ = a.code+b.code
    exact_mod_cast hv
  · rw [len_plus]
    exact max_le_max h.len g.len
  · change |(S:ℝ)*(x+y)-_| ≤ (a.err+b.err:ℤ)
    rw [ev_plus,Int.cast_add,mul_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add h.err g.err)

theorem Fits.neg (h : Fits t a x) : Fits t (-a) (-x) := by
  obtain ⟨p,h⟩ := h
  refine ⟨scale (-1) p,?_,?_,?_,?_⟩
  · have hv := ev_scale (-1) p (B:ℝ)
    rw [atZ_ev,atZ_ev,Int.cast_neg,Int.cast_one,neg_one_mul,h.code] at hv
    change _ = -a.code
    exact_mod_cast hv
  · rw [len_scale]
    exact h.len
  · rw [wt_scale,abs_neg,abs_one,one_mul]
    exact h.mass
  · rw [ev_scale,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg,neg_sub_neg,abs_sub_comm]
    exact h.err

theorem Fits.sub (h : Fits t a x) (g : Fits t b y) : Fits t (a-b) (x-y) := by
  rw [sub_eq_add_neg x y]
  exact h.add g.neg

theorem Fits.trim (h : Fits t a x) : Fits t a.trim x := by
  unfold Model.trim
  split_ifs with ht
  · obtain ⟨p,h⟩ := h
    have hu : 4*wt p < Pack.unit slots :=
      (mul_le_mul_of_nonneg_left h.mass (by norm_num)).trans_lt ht.2.1
    obtain ⟨hv,hw,hc⟩ := Pack.trim slots cap p hu (by change 2 * |atZ p B| ≤ _;rw [h.code];exact ht.2.2)
    exact ⟨p.take cap,hc.trans h.code,by rw [List.length_take]; exact min_le_left _ _,
      hw.le.trans h.mass,by rw [hv];exact h.err⟩
  · exact h

theorem Fits.check (h : Fits t a y) (ht : |t| ≤ 1) (hc : a.check) : |y| ≤ 1/10^610 := by
  obtain ⟨p,h⟩ := h
  have hw : 4*wt p < Pack.unit slots := (mul_le_mul_of_nonneg_left h.mass (by norm_num)).trans_lt hc.1
  have hz := Pack.round_zero slots 182 a.len p (by decide) hw h.len (by
    change Pack.round slots 182 a.len (atZ p B) = 0
    rw [h.code]; exact hc.2.2)
  have he : wt p ≤ (a.len:ℤ)*Pack.unit 182 := hz.trans
    (mul_le_mul_of_nonneg_left (by decide +kernel : Pack.unit 182/2 ≤ Pack.unit 182) (Int.natCast_nonneg a.len))
  have hr : (wt p+a.err)*10^610 ≤ S :=
    (mul_le_mul_of_nonneg_right (add_le_add he (le_refl a.err)) (by positivity : (0:ℤ) ≤ 10^610)).trans hc.2.1
  have hd : ((wt p:ℝ)+(a.err:ℝ))*10^610 ≤ S := by exact_mod_cast hr
  have hd' := (le_div_iff₀ (by positivity : (0:ℝ)<10^610)).mpr hd
  have h₀ : |(S:ℝ)*y| ≤ (wt p:ℝ)+a.err := by
    linarith only [bound p ht,h.err,abs_sub_abs_le_abs_sub ((S:ℝ)*y) (ev p t)]
  rw [abs_mul,abs_of_pos Sr] at h₀
  apply le_of_mul_le_mul_left _ Sr
  rw [mul_one_div]
  exact h₀.trans hd'
end
end Full77.Packed.Model
