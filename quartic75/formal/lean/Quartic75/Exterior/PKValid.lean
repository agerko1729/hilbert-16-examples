import Quartic75.Exterior.PKValidBase
import Quartic75.Exterior.PKModel

/-! # Real arc panels certified by integer inequalities -/
namespace PKChord.Cert
open PKChord.Panel
open MidChord.Poly MidChord.Poly.Model
noncomputable section
set_option autoImplicit false

variable {r0 u0 : ℤ} {digits : ℕ} {t : ℝ}

private theorem ev_zero (p : P) : ev p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp [ev]

theorem tauLower_le (hp : 0 < tauR r0) : (tauLower r0:ℝ) ≤ (S:ℝ)*tau (ell r0) := by
  have h := tauM_fit hp (show |(0:ℝ)| ≤ 1 by norm_num)
  unfold Fits at h
  rw [ev_zero] at h
  rw [tauLower,Int.cast_sub]
  linarith only [(abs_le.mp h).1]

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

theorem ArcData.Valid.panel (p : s.Valid r0 u0 digits sym) (hp : 0 < tauR r0) :
    ArcPanel (ell r0) (val u0) (1/10^digits) sym (val s.a) (val s.b) (val s.ji) (val s.jf)
      (eval s.j) (eval s.v) (eval s.w) (eval (diff s.prim)) where
  le := div_le_div_of_nonneg_right (Int.cast_le.mpr p.le) Sp.le
  dj := fun t => (eval_der s.j t).differentiableAt
  cr := Model.continuous _
  ini := by simpa only [Int.cast_neg,Int.cast_one] using marker hp p.ini
  term := by simpa only [Int.cast_one] using marker hp p.term
  ode t ht := by
    have h := (s.fitOde (u0:=u0) hp (abs_le.mpr ht)).size (abs_le.mpr ht)
    have ho : ((s.ode r0 u0).absSize:ℝ)*(10^digits*100000) ≤ (tauLower r0:ℝ) := by
      exact_mod_cast p.ode
    have h' := error_j (r0:=r0) (digits:=digits) (c:=1) h (by
      rw [one_mul]
      exact ho.trans (tauLower_le hp))
    simpa only [one_mul] using h'
  res t ht := by
    have h := abs_le.mpr ht
    refine ⟨div_nonneg (ev_pos s.v p.vpos h) Sp.le,div_nonneg (ev_pos s.w p.wpos h) Sp.le,?_,?_,?_⟩
    · exact error_of_size ((s.fitV hp h).size h) p.v_res
    · exact error_of_size ((s.fitW hp h).size h) p.w_res
    · exact error_of_size ((s.fitDensity sym hp h).size h) p.r_res

theorem ArcData.Valid.sum (p : s.Valid r0 u0 digits sym) (hp : 0 < tauR r0) :
    ASum (ell r0) (val u0) (1/10^digits) sym 1 (val s.a) (val s.b) (val s.ji) (val s.jf)
      (val (WideChord.Check.integral s.prim)) := by
  rw [← WideChord.Check.int_eq]
  exact .one (p.panel hp)

#print axioms ArcData.Valid.sum
end
end PKChord.Cert
