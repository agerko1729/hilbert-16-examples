import Quartic75.Late.LLValidBase
import Quartic75.Late.LLModel

/-! # Real arc panels certified by integer inequalities -/
namespace LateChord.Cert
open MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false

variable {r0 : ℤ} {digits : ℕ} {t : ℝ}

private theorem ev_zero (p : P) : ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [ev]

theorem tauLower_le (hp : 0 < tauR r0) : (tauLower r0:ℝ) ≤ (S:ℝ)*tau (ell r0) := by
  have h := tauM_fit hp (show |(0:ℝ)| ≤ 1 by norm_num)
  unfold Fits at h
  rw [ev_zero] at h
  rw [tauLower,Int.cast_sub]
  linarith only [(abs_le.mp h).1]

private theorem ev_upper (p : P) (ht : |t| ≤ 1) : ev p t ≤ ((p.headD 0+wt p.tail:ℤ):ℝ) := by
  cases p with
  | nil => simp [ev,wt]
  | cons c p =>
    change (c:ℝ)+t*ev p t ≤ ((c+wt p:ℤ):ℝ)
    rw [Int.cast_add]
    have h : |t*ev p t| ≤ (wt p:ℝ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (MidChord.Poly.bound p ht)
    exact add_le_add le_rfl (abs_le.mp h).2

private theorem error_of_size {v : ℝ} {e : ℤ}
    (hs : (S:ℝ)*|v| ≤ e) (he : e*10^digits ≤ S) : |v| ≤ 1/10^digits := by
  have hh : (e:ℝ)*10^digits ≤ S := by exact_mod_cast he
  have hz : (e:ℝ) ≤ (S:ℝ)*(1/10^digits) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr hh
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

private theorem error_j {v c : ℝ} {e : ℤ}
    (hs : (S:ℝ)*|v| ≤ e) (he : (e:ℝ)*(10^digits*100000) ≤ c*((S:ℝ)*tau (ell r0))) :
    |v| ≤ c*jtol (ell r0) (1/10^digits) := by
  have hz : (e:ℝ) ≤ (S:ℝ)*(c*jtol (ell r0) (1/10^digits)) := by
    calc
      (e:ℝ) ≤ c*((S:ℝ)*tau (ell r0))/(10^digits*100000) :=
        (le_div_iff₀ (by positivity)).mpr he
      _ = _ := by unfold jtol; ring
  exact le_of_mul_le_mul_left (hs.trans hz) Sp

private theorem marker {p : P} {z ji : ℤ} (hp : 0 < tauR r0)
    (he : |atZ p z-ji| * (10^digits*100000) ≤ 2*tauLower r0) :
    |eval p z-val ji| ≤ 2*jtol (ell r0) (1/10^digits) := by
  have h : (S:ℝ)*|eval p z-val ji| = ((|atZ p z-ji|:ℤ):ℝ) := by
    rw [eval,val,atZ_ev,← sub_div,abs_div,abs_of_pos Sp,mul_div_cancel₀ _ Sp.ne',
      Int.cast_abs,Int.cast_sub]
  have ho : ((|atZ p z-ji|:ℤ):ℝ)*(10^digits*100000) ≤ 2*(tauLower r0:ℝ) := by
    exact_mod_cast he
  exact error_j h.le (ho.trans (mul_le_mul_of_nonneg_left (tauLower_le hp) (by norm_num)))

variable {s : ArcData} {sym : Bool}

theorem ArcData.Valid.panel (p : s.Valid r0 digits sym) (hp : 0 < tauR r0) :
    ArcPanel (ell r0) (1/10^digits) sym (val s.a) (val s.b) (val s.ji) (val s.jf)
      (eval s.j) (eval s.v) (eval s.w) (eval (diff s.prim)) where
  le := div_le_div_of_nonneg_right (Int.cast_le.mpr p.le) Sp.le
  dj := fun t => (eval_der s.j t).differentiableAt
  cr := Model.continuous _
  v_pos t ht := div_nonneg (ev_pos s.v p.vpos (abs_le.mpr ht)) Sp.le
  v_bound t ht := by
    apply (div_le_iff₀ Sp).mpr
    exact (ev_upper s.v (abs_le.mpr ht)).trans (by exact_mod_cast p.vbound)
  w_pos t ht := div_nonneg (ev_pos s.w p.wpos (abs_le.mpr ht)) Sp.le
  w_bound t ht := by
    apply (div_le_one Sp).mpr
    exact (ev_upper s.w (abs_le.mpr ht)).trans (Int.cast_le.mpr p.wbound)
  ini := by simpa only [Int.cast_neg,Int.cast_one] using marker hp p.ini
  term := by simpa only [Int.cast_one] using marker hp p.term
  ode t ht := by
    have h := (s.fitOde (abs_le.mpr ht)).size (abs_le.mpr ht)
    have ho : (s.ode.absSize:ℝ)*(10^digits*100000) ≤ (tauLower r0:ℝ) := by
      exact_mod_cast p.ode
    have h' := error_j (r0:=r0) (digits:=digits) (c:=1) h (by
      rw [one_mul]
      exact ho.trans (tauLower_le hp))
    simpa only [one_mul] using h'
  v_res t ht := error_of_size ((s.fitV hp (abs_le.mpr ht)).size (abs_le.mpr ht)) p.v_res
  w_res t ht := error_of_size ((s.fitW hp (abs_le.mpr ht)).size (abs_le.mpr ht)) p.w_res
  r_res t ht := error_of_size ((s.fitDensity sym hp (abs_le.mpr ht)).size (abs_le.mpr ht)) p.r_res

theorem ArcData.Valid.sum (p : s.Valid r0 digits sym) (hp : 0 < tauR r0) :
    ASum (ell r0) (1/10^digits) sym 1 (val s.a) (val s.b) (val s.ji) (val s.jf)
      (val (WideChord.Check.integral s.prim)) := by
  rw [← WideChord.Check.int_eq]
  exact .one (p.panel hp)

#print axioms ArcData.Valid.sum
end
end LateChord.Cert
