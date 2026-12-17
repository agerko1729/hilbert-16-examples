import Quartic75.Tangency.DYComplexData
import Quartic75.Tangency.DYComplexRadical

/-!
# Holomorphic chord integrand near the wall contact

The first argument is the wall abscissa. The second is the height
excess above the chosen level. The subtraction at zero height excess
is included in R.
-/
namespace Dyadic.ComplexForm
open Quartic75
noncomputable section
local notation "δ" => ChordForm.delta

def H (a b c : ℚ) (s : ℂ) :=
  (z Data.m-1)*z a + z Data.m*z b*s + (z Data.m+3/2)*z c*s^2

def R (d : ℝ) (V L y : ℂ) :=
  (V/L) * (ComplexRadical.factored (L/((d:ℂ)*V^2)) (z Data.m*y) - 1)

def integrand (x y : ℂ) :=
  -deriv F x*y + (-2*x)/(Q x)^2 *
    (H Data.a0 Data.a1 Data.a2 (Q x) * R (-δ) (W x) (K x) y -
     H Data.a3 Data.a4 Data.a5 (Q x) * R δ (U x) (K x) y)

private theorem delta_lower : 10 ≤ ‖(δ:ℂ)‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ChordForm.delta_pos]
  unfold ChordForm.delta
  linarith only [Chart.q_bounds.1,Chart.p_bounds.2]

private theorem neg_delta_lower : 10 ≤ ‖((-δ:ℝ):ℂ)‖ := by
  simpa only [Complex.ofReal_neg,norm_neg] using delta_lower

private theorem radius {d : ℝ} {V L y : ℂ} (hd : 10 ≤ ‖(d:ℂ)‖)
    (hv : 5/100 ≤ ‖V‖) (hL : ‖L‖ ≤ 2) (hy : ‖y‖ < 1/10^7) :
    ‖L/((d:ℂ)*V^2)‖ * (2*‖z Data.m*y‖) < 1 ∧ ‖z Data.m*y‖ ≤ 1 := by
  have h := ndiv hL (lower_prod hd (lower_pow hv (by norm_num) 2) (by norm_num)) (by norm_num)
  have ht := nprod nm hy.le
  have h' := mul_le_mul h (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by norm_num)
  exact ⟨h'.trans_lt (by norm_num),ht.trans (by norm_num)⟩

private theorem R_bound {d : ℝ} {V L y : ℂ} (hd : 10 ≤ ‖(d:ℂ)‖)
    (hl : 5/100 ≤ ‖V‖) (hu : ‖V‖ ≤ 1) (hL : 1/10 ≤ ‖L‖ ∧ ‖L‖ ≤ 2)
    (hy : ‖y‖ < 1/10^7) : ‖R d V L y‖ ≤ 70 := by
  obtain ⟨ha,hb⟩ := radius hd hl hL.2 hy
  have hr := nminus (ComplexRadical.bound ha hb) (show ‖(1:ℂ)‖ ≤ 1 by simp)
  exact (nprod (ndiv hu hL.1 (by norm_num)) hr).trans (by norm_num)

private theorem H_bound {a b c : ℚ} {s : ℂ}
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) (hq : ‖s‖ ≤ 2) :
    ‖H a b c s‖ ≤ 10^5 := by
  have h1 := nprod (nminus nm (show ‖(1:ℂ)‖ ≤ 1 by simp)) (six ha)
  have h2 := nprod (nprod nm (six hb)) hq
  have h3 := nprod (nprod (nplus nm (show ‖(3:ℂ)/2‖ ≤ 2 by norm_num)) (six hc)) (npow hq 2)
  exact (nplus (nplus h1 h2) h3).trans (by norm_num)

theorem bound {x y : ℂ} (hx : ‖x-(Contact.xi:ℂ)‖ < 5/10000) (hy : ‖y‖ < 1/10^7) :
    ‖integrand x y‖ < 10^11 := by
  have h0 := near hx
  have hx' : ‖x‖ ≤ 1/100 := h0.trans (by norm_num)
  obtain ⟨hu,hu',hw,hw'⟩ := UW_bound hx'
  obtain ⟨hq,hq'⟩ := Q_bound hx'
  have hk := K_bound hx'
  have hk1 := R_bound neg_delta_lower hw (hw'.trans (by norm_num)) hk hy
  have hk2 := R_bound delta_lower hu (hu'.trans (by norm_num)) hk hy
  have h1 := H_bound Data.a0_size Data.a1_size Data.a2_size hq'
  have h2 := H_bound Data.a3_size Data.a4_size Data.a5_size hq'
  have hd : ‖-deriv F x‖ ≤ 10^10 := by rw [norm_neg]; exact deriv_bound h0
  have hm := ndiv (nprod (show ‖(-2:ℂ)‖ ≤ 2 by norm_num) hx')
    (lower_pow hq (by norm_num) 2) (by norm_num)
  exact (nplus (nprod hd hy.le) (nprod hm (nminus (nprod h1 hk1) (nprod h2 hk2)))).trans_lt
    (by norm_num)

private theorem first {x y : ℂ} {V : ℂ → ℂ} (ha : AnalyticAt ℂ V x) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => V p.1) (x,y) := ha.comp analyticAt_fst

private theorem R_analytic {d : ℝ} {x y : ℂ} {V : ℂ → ℂ} (hd : 10 ≤ ‖(d:ℂ)‖)
    (hv : 5/100 ≤ ‖V x‖) (hx : ‖x‖ ≤ 1/100) (hy : ‖y‖ < 1/10^7)
    (ha : AnalyticAt ℂ V x) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => R d (V p.1) (K p.1) p.2) (x,y) := by
  obtain ⟨hl,hu⟩ := K_bound hx
  have hk : K x ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/10).trans_le hl)
  have hn : (d:ℂ)*V x^2 ≠ 0 :=
    mul_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ)<10).trans_le hd))
      (pow_ne_zero 2 (norm_pos_iff.mp ((by norm_num : (0:ℝ)<5/100).trans_le hv)))
  obtain ⟨h1,h2⟩ := radius hd hv hu hy
  have hV : AnalyticAt ℂ (fun p : ℂ × ℂ => V p.1) (x,y) := ha.comp analyticAt_fst
  have hK : AnalyticAt ℂ (fun p : ℂ × ℂ => K p.1) (x,y) :=
    first (V:=K) (by unfold K U W; fun_prop)
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ => (K p.1/((d:ℂ)*V p.1^2), z Data.m*p.2)) (x,y) :=
    (hK.fun_div (analyticAt_const.fun_mul (hV.fun_pow 2)) hn).prod
      (analyticAt_const.fun_mul analyticAt_snd)
  have hw := (ComplexRadical.analytic h1 h2).comp (x:=(x,y))
    (f:=fun p : ℂ × ℂ => (K p.1/((d:ℂ)*V p.1^2), z Data.m*p.2)) hp
  exact (hV.fun_div hK hk).fun_mul (hw.fun_sub analyticAt_const)

theorem analytic {x y : ℂ} (hx : ‖x-(Contact.xi:ℂ)‖ < 5/10000) (hy : ‖y‖ < 1/10^7) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => integrand p.1 p.2) (x,y) := by
  have hx' : ‖x‖ ≤ 1/100 := (near hx).trans (by norm_num)
  obtain ⟨hu,_,hw,_⟩ := UW_bound hx'
  have hn := pow_ne_zero 2 (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/10).trans_le (Q_bound hx').1))
  have hu' := R_analytic delta_lower hu hx' hy (by unfold U; fun_prop)
  have hw' := R_analytic neg_delta_lower hw hx' hy (by unfold W; fun_prop)
  have hf : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv F p.1) (x,y) :=
    first (V:=deriv F) (F_analytic hx').deriv
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ => (-2*p.1)/Q p.1^2) (x,y) := by
    apply first (V:=fun a => (-2*a)/Q a^2)
    unfold Q U W
    fun_prop (disch := assumption)
  have ht (a b c : ℚ) : AnalyticAt ℂ (fun p : ℂ × ℂ => H a b c (Q p.1)) (x,y) := by
    apply first (V:=fun z => H a b c (Q z))
    unfold H Q U W
    fun_prop
  exact (hf.fun_neg.fun_mul analyticAt_snd).fun_add
    (hq.fun_mul (((ht _ _ _).fun_mul hw').fun_sub ((ht _ _ _).fun_mul hu')))

private theorem R_real {d V L y : ℝ} (hd : 10 ≤ ‖(d:ℂ)‖)
    (hv : 5/100 ≤ ‖(V:ℂ)‖) (hL : ‖(L:ℂ)‖ ≤ 2) (hy : ‖(y:ℂ)‖ < 1/10^7) :
    R d V L y = ↑(ChordForm.radical d V L (Chart.m*y) - V/L : ℝ) := by
  obtain ⟨ha,hb⟩ := radius hd hv hL hy
  have e1 : (↑(L/(d*V^2)):ℂ) = (L:ℂ)/((d:ℂ)*(V:ℂ)^2) := by push_cast; rfl
  have e2 : (↑(Chart.m*y):ℂ) = z Data.m*(y:ℂ) := by rw [Complex.ofReal_mul]; rfl
  rw [← e1,← e2] at ha
  rw [← e2] at hb
  rw [R,← e1,← e2,ComplexRadical.real_eq ha hb]
  unfold ChordForm.radical
  push_cast
  ring

theorem real_eq {x y : ℝ} (hx : |x-Contact.xi| < 5/10000) (hy : |y| < 1/10^7) :
    integrand x y = (ChordForm.integrand x y:ℂ) := by
  have hx' : ‖(x:ℂ)-(Contact.xi:ℂ)‖ < 5/10000 := by
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using hx
  have hy' : ‖(y:ℂ)‖ < 1/10^7 := by simpa using hy
  have ht : ‖(x:ℂ)‖ ≤ 1/100 := (near hx').trans (by norm_num)
  obtain ⟨hu,_,hw,_⟩ := UW_bound ht
  have hk := (K_bound ht).2
  rw [U_real] at hu
  rw [W_real] at hw
  rw [K_real] at hk
  rw [integrand,deriv_real ht,Q_real,K_real,W_real,U_real,
    R_real neg_delta_lower hw hk hy',R_real delta_lower hu hk hy']
  simp only [ChordForm.integrand,H,z,ChordForm.H₁,ChordForm.H₂,ChordForm.H,Chart.m]
  push_cast
  rfl


end
end Dyadic.ComplexForm
