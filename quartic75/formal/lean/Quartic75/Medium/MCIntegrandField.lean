import Quartic75.Medium.MCIntegrandGeom

/-! # Bounds for the reductions of the regular differential -/
namespace MidChord.Dens
noncomputable section
open Quartic75 Function
set_option autoImplicit false

theorem g_size : |(Data.g:ℝ)| ≤ 6 := by exact_mod_cast Data.g_size
theorem a0_size : |(Data.a0:ℝ)| ≤ 6 := by exact_mod_cast Data.a0_size
theorem a1_size : |(Data.a1:ℝ)| ≤ 6 := by exact_mod_cast Data.a1_size
theorem a2_size : |(Data.a2:ℝ)| ≤ 6 := by exact_mod_cast Data.a2_size
theorem a3_size : |(Data.a3:ℝ)| ≤ 6 := by exact_mod_cast Data.a3_size
theorem a4_size : |(Data.a4:ℝ)| ≤ 6 := by exact_mod_cast Data.a4_size
theorem a5_size : |(Data.a5:ℝ)| ≤ 6 := by exact_mod_cast Data.a5_size

theorem Two.over {a b c d e t : ℝ} {f g : FN} (h : Two f a b c)
    (hi : Two (fun p => (g p)⁻¹) d e t) :
    Two (fun p => f p/g p) (a*d) (b*d+a*e) (c*d+2*b*e+a*t) := by
  simpa only [div_eq_mul_inv] using h.mul hi

theorem Low.mul {m n : ℝ} {f g : FN} (h : Low f m) (l : Low g n)
    (hm : 0 < m) (hn : 0 < n) : Low (fun p => f p*g p) (m*n) := by
  intro p hp
  rw [show 1/(m*n) = (1/m)*(1/n) by ring]
  exact mul_le_mul (h p hp) (l p hp) (by positivity) (h.pos hm p hp).le

private theorem tjet : Two (lift Aux.T true) 24 100 200 := by
  have h₀ : |(Data.t0:ℝ)| ≤ 6 := by exact_mod_cast Data.t0_size
  have h₁ : |(Data.t1:ℝ)| ≤ 6 := by exact_mod_cast Data.t1_size
  have h₃ : |(Data.t3:ℝ)| ≤ 6 := by exact_mod_cast Data.t3_size
  have h₅ : |(Data.t5:ℝ)| ≤ 6 := by exact_mod_cast Data.t5_size
  have hx := coord true
  have h := (((Two.const h₀).add (hx.scale h₁)).add ((hx.sq.mul hx).scale h₃)).add
    ((hx.sq.sq.mul hx).scale h₅)
  rw [show lift Aux.T true = fun p => Data.t0 + Data.t1 * atc true p +
    Data.t3 * ((atc true p)^2 * atc true p) +
    Data.t5 * (((atc true p)^2)^2 * atc true p) by funext p; unfold lift Aux.T; ring]
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

private theorem quad {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Two (fun p => a+b*Q p.1+c*(Q p.1)^2) 18 100 300 := by
  have h := ((Two.const ha).add ((qjet true).scale hb)).add ((qjet true).sq.scale hc)
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

theorem Hjet {a b c : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6) :
    Two (fun p => Dyadic.ChordForm.H a b c (Q p.1)) (10^5) (10^6) (10^7) := by
  have h₁ : |Chart.m-1| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
  have h₂ : |Chart.m+3/2| ≤ 1000 := by
    rw [abs_le]; constructor <;> linarith only [Chart.m_bounds.1,Chart.m_bounds.2]
  have h := ((Two.const (prod h₁ ha)).add ((qjet true).scale (prod m_size hb))).add
    ((qjet true).sq.scale (prod h₂ hc))
  exact h.mono (by norm_num) (by norm_num) (by norm_num)

theorem wallF : Two (lift Dyadic.ChordForm.wallF true) (10^7) (10^11) (10^15) := by
  have A₁ := quad a0_size a1_size a2_size
  have A₂ := quad a3_size a4_size a5_size
  have E := (A₁.mul (wallW true)).sub (A₂.mul (wallU true))
  have h₁ := ((E.sub ((wallK true).scale g_size)).scale m_size).sub tjet
  have h₂ := ((qjet true).mul (wallK true)).inv (by norm_num)
    ((q_low true).mul (k_low true) (by norm_num) (by norm_num))
  exact (h₁.over h₂).mono (by norm_num) (by norm_num) (by norm_num)

private theorem ca_size : |Dyadic.Contact.a| ≤ 26 := by
  unfold Dyadic.Contact.a
  rw [pow_two,pow_two]
  exact (plus (prod p_size (prod c_size c_size)) (prod q_size (prod e_size e_size))).trans
    (by norm_num)

private theorem cb_size : |Dyadic.Contact.b| ≤ 12 := by
  have h : |Dyadic.ChordForm.delta| ≤ 12 := by
    rw [abs_of_pos Dyadic.ChordForm.delta_pos]; exact delta_range.2
  exact (prod (prod (prod h c_size) e_size) d_size).trans (by norm_num)

theorem neg2 : |(-2:ℝ)| ≤ 2 := by norm_num

theorem dfjet : Two (lift df true) (10^3) (10^7) (10^12) := by
  have hq := (qjet true).inv (by norm_num) (q_low true)
  have hl : Low (fun p => Chart.m*K p.1) 1 := by
    intro p hp
    linarith only [mul_le_mul Chart.m_bounds.1.le (K_bounds hp.1).1 (by norm_num) Chart.m_pos.le]
  have hk := ((wallK true).scale m_size).inv (by norm_num) hl
  have h := ((Two.const cb_size).sub ((coord true).scale ca_size)).scale
    (show |(2:ℝ)| ≤ 2 by norm_num)
  exact ((((coord true).scale neg2).over hq).add (h.over hk)).mono
    (by norm_num) (by norm_num) (by norm_num)

theorem dz {l z w : FN} (hl : Two l 1 (10^6) (10^12)) (hl' : Low l 10)
    (hu : Two z 1 (10^9) (10^19)) (hw : Two w 1 (10^9) (10^19)) :
    Two (fun p => Dyadic.ChordForm.dzCoeff (Q p.1) (l p) (z p) (w p)) (10^9) (10^18) (10^28) := by
  have h₁ := Hjet a0_size a1_size a2_size
  have h₂ := Hjet a3_size a4_size a5_size
  have h := (h₁.mul hw).sub (h₂.mul hu)
  have hq := (qjet true).sq
  have hq' : Low (fun p => (Q p.1)^2) (10*10) := by
    simpa only [pow_two, lift, atc, if_true] using
      (q_low true).mul (q_low true) (by norm_num) (by norm_num)
  have hq₁ := hq.inv (by norm_num) hq'
  have hq₂ := (hq.mul hl).inv (by norm_num) (hq'.mul hl' (by norm_num) (by norm_num))
  exact (((Two.const (prod g_size m_size)).over hq₁).sub (h.over hq₂)).mono
    (by norm_num) (by norm_num) (by norm_num)

end
end MidChord.Dens
