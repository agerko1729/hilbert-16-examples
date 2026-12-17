import Quartic75.Center.WCIntegrandGeom

/-! # Sizes and first and second derivatives of both wide-chord densities -/
namespace WideChord
open Quartic75 Function
noncomputable section
set_option autoImplicit false
namespace Dens

variable {v : Bool}

theorem Two.over {a b c d e t : ℝ} {f g : FN} (h : Two (S v) f a b c)
    (hi : Two (S v) (fun p => (g p)⁻¹) d e t) :
    Two (S v) (fun p => f p/g p) (a*d) (b*d+a*e) (c*d+2*b*e+a*t) := by
  simpa only [div_eq_mul_inv] using h.mul hi

theorem Low.mul {m n : ℝ} {f g : FN} (h : Low (S v) f m) (l : Low (S v) g n)
    (hm : 0 < m) (hn : 0 < n) : Low (S v) (fun p => f p*g p) (m*n) := by
  intro p hp
  rw [show 1/(m*n) = (1/m)*(1/n) by ring]
  exact mul_le_mul (h p hp) (l p hp) (by positivity) (h.pos hm p hp).le

private theorem tjet : Two (S false) (lift Aux.T false) 24 100 200 := by
  have h₀ : |(Data.t0:ℝ)| ≤ 6 := by exact_mod_cast Data.t0_size
  have h₁ : |(Data.t1:ℝ)| ≤ 6 := by exact_mod_cast Data.t1_size
  have h₃ : |(Data.t3:ℝ)| ≤ 6 := by exact_mod_cast Data.t3_size
  have h₅ : |(Data.t5:ℝ)| ≤ 6 := by exact_mod_cast Data.t5_size
  have hx := coord (v:=false) false
  have h := (((Two.const h₀).add (hx.scale h₁)).add ((hx.sq.mul hx).scale h₃)).add
    ((hx.sq.sq.mul hx).scale h₅)
  rw [show lift Aux.T false = fun p => Data.t0 + Data.t1 * atc false p +
    Data.t3 * ((atc false p)^2 * atc false p) +
    Data.t5 * (((atc false p)^2)^2 * atc false p) by funext p; unfold lift Aux.T; ring]
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

private theorem quad {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Two (S false) (fun p => a+b*Q p.2+c*(Q p.2)^2) 18 100 300 := by
  have h := ((Two.const ha).add ((qjet false).scale hb)).add ((qjet false).sq.scale hc)
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

theorem Hjet {f : FN} (hf : Two (S v) f 1 4 4) {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Two (S v) (fun p => Dyadic.ChordForm.H a b c (f p)) (10^5) (10^6) (10^7) := by
  have h₁ : |Chart.m-1| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
  have h₂ : |Chart.m+3/2| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
  have h := ((Two.const (prod h₁ ha)).add (hf.scale (prod m_size hb))).add
    (hf.sq.scale (prod h₂ hc))
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

private theorem ca_size : |Dyadic.Contact.a| ≤ 26 := by
  unfold Dyadic.Contact.a
  rw [pow_two,pow_two]
  exact (plus (prod p_size (prod c_size c_size)) (prod q_size (prod e_size e_size))).trans
    (by norm_num)

private theorem cb_size : |Dyadic.Contact.b| ≤ 12 := by
  have h : |Dyadic.ChordForm.delta| ≤ 12 := by
    rw [abs_of_pos Dyadic.ChordForm.delta_pos]; exact delta_range.2
  exact (prod (prod (prod h c_size) e_size) d_size).trans (by norm_num)

private theorem zjet' : Two (S true) (atc true) 1 4 4 :=
  zjet.mono le_rfl (by norm_num) (by norm_num)

theorem arcjet : Two (S true) (uncurry arc) (10^20) (10^32) (10^40) := by
  have h₁ := (Hjet zjet' a0_size a1_size a2_size).mul wjet
  have h₂ := (Hjet zjet' a3_size a4_size a5_size).mul ujet
  have hd : Low (S true) (fun p => (p.1)^2*k p.1 p.2) (100*100*100) := by
    intro p hp
    change _ ≤ p.1^2*k p.1 p.2
    rw [pow_two]
    exact ((zlow.mul zlow (by norm_num) (by norm_num)).mul klow (by norm_num) (by norm_num)) p hp
  exact ((h₂.sub h₁).over ((zjet.sq.mul kjet).inv (by norm_num) hd)).mono
    (by norm_num) (by norm_num) (by norm_num)

private theorem numjet : Two (S false) (lift num false) (10^9) (10^11) (10^13) := by
  have hx := coord (v:=false) false
  have hz := qjet false
  have hk := wallK false
  have hu := wallU false
  have hw := wallW false
  have h2 := Two.const (S:=S false) (show |(2:ℝ)| ≤ 2 by norm_num)
  have hm := Two.const (S:=S false) m_size
  have E := ((quad a0_size a1_size a2_size).mul hw).sub ((quad a3_size a4_size a5_size).mul hu)
  have fa := ((E.sub (hk.scale g_size)).scale m_size).sub tjet
  have grad := (Two.const cb_size).sub (hx.scale ca_size)
  have fb := (((hx.scale neg2).mul hm).mul hk).add ((h2.mul grad).mul hz)
  have hc := ((Hjet hz a0_size a1_size a2_size).mul hw).sub
    ((Hjet hz a3_size a4_size a5_size).mul hu)
  exact ((fa.mul fb).add ((((h2.mul hx).mul hm).mul hk).mul hc)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem walljet : Two (S false) (lift wall false) (10^20) (10^32) (10^40) := by
  have hd : Low (S false) (lift den false) (10^6) := by
    intro p hp
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) (Q_bounds hp.2).1 2
    have hk := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) (K_bounds hp.2).1 2
    have hm : 100 ≤ Chart.m := by linarith only [Chart.m_bounds.1]
    have h := mul_le_mul hm hq (by norm_num) Chart.m_pos.le
    exact le_trans (by norm_num) (mul_le_mul h hk (by norm_num)
      (mul_nonneg Chart.m_pos.le (sq_nonneg _)))
  have hinv := (((qjet false).sq.scale m_size).mul (wallK false).sq).inv (by norm_num) hd
  exact (numjet.over hinv).mono (by norm_num) (by norm_num) (by norm_num)

end Dens
variable {x z b : ℝ}

private theorem mem_arc (hz : z ∈ span) (hb : b ∈ right) : (z,b) ∈ Dens.S true := ⟨hz,hb⟩
private theorem mem_wall (hx : x ∈ domain) : ((926/1000:ℝ),x) ∈ Dens.S false :=
  ⟨by norm_num [span],hx⟩

theorem arc_bound (hz : z ∈ span) (hb : b ∈ right) : |arc z b| ≤ 10^20 :=
  Dens.arcjet.val (z,b) (mem_arc hz hb)

theorem arcz_bound (hz : z ∈ span) (hb : b ∈ right) : |deriv (fun t => arc t b) z| ≤ 10^32 :=
  Dens.arcjet.first true (z,b) (mem_arc hz hb)

theorem arcb_bound (hz : z ∈ span) (hb : b ∈ right) : |deriv (arc z) b| ≤ 10^32 :=
  Dens.arcjet.first false (z,b) (mem_arc hz hb)

theorem arcbb_bound (hz : z ∈ span) (hb : b ∈ right) : |deriv (deriv (arc z)) b| ≤ 10^40 :=
  Dens.arcjet.second (Dens.sopen true) false false (z,b) (mem_arc hz hb)

theorem wall_bound (hx : x ∈ domain) : |wall x| ≤ 10^20 :=
  Dens.walljet.val (926/1000,x) (mem_wall hx)

theorem wall_der_bound (hx : x ∈ domain) : |deriv wall x| ≤ 10^32 :=
  Dens.walljet.first false (926/1000,x) (mem_wall hx)

theorem wall_dd_bound (hx : x ∈ domain) : |deriv (deriv wall) x| ≤ 10^40 :=
  Dens.walljet.second (Dens.sopen false) false false (926/1000,x) (mem_wall hx)

theorem H1_bound (hz : z ∈ span) : |Dyadic.ChordForm.H₁ z| ≤ 10^5 :=
  (Dens.Hjet Dens.zjet' Dens.a0_size Dens.a1_size Dens.a2_size).val (z,91155/1000000)
    (mem_arc hz (show (91155/1000000:ℝ) ∈ right by norm_num [right]))

theorem H2_bound (hz : z ∈ span) : |Dyadic.ChordForm.H₂ z| ≤ 10^5 :=
  (Dens.Hjet Dens.zjet' Dens.a3_size Dens.a4_size Dens.a5_size).val (z,91155/1000000)
    (mem_arc hz (show (91155/1000000:ℝ) ∈ right by norm_num [right]))

#print axioms arcbb_bound
#print axioms wall_dd_bound

end
end WideChord
