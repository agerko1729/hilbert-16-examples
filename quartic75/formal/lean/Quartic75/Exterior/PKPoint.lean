import Quartic75.Exterior.PKPointRad

/-! # From the cleared polynomial residuals to the peak density -/
namespace PKChord
noncomputable section
open Quartic75 Set LateChord.ArcSize
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l a₀ tol s d j v w r : ℝ} {sym : Bool}

private theorem weighted {a b c X Y : ℝ}
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hc : |c| ≤ 6)
    (hY : |Y| ≤ 1) (hd : |t s*j*(X-Y)| ≤ 3*10^9*tol) :
    |t s*j*(Dyadic.ChordForm.H a b c (zz (PKChord.b l) a₀ s)*X) -
      t s*J l s*(Dyadic.ChordForm.H a b c (z l s)*Y)| ≤ 10^14*tol := by
  let F := Dyadic.ChordForm.H a b c
  let z0 := zz (PKChord.b l) a₀ s
  have hz0 : |z0| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hn.zmem.1],by linarith only [hn.zmem.2,ht.turn.2]⟩
  have hz : |z l s| ≤ 1 := by rw [abs_of_pos (ht.z_pos hs)]; linarith only [(ht.z_bounds hs).2]
  have h1 := H_size ha hb hc hz0
  have h2 := H_size ha hb hc hz
  have hD : |F z0-F (z l s)| ≤ 18000*10^4*tol :=
    (H_diff hb hc hz0 hz).trans (by linarith only [hn.zerr])
  have hw : |t s| ≤ 1 := by rw [abs_of_nonneg (t_nn hs)]; linarith only [t_bound s]
  have hX := prod h1 hd
  have hZ := prod (prod hw hY) (plus (prod hn.jsize hD) (prod hn.jerr h2))
  change |t s*j*(F z0*X)-t s*J l s*(F (z l s)*Y)| ≤ _
  rw [show t s*j*(F z0*X)-t s*J l s*(F (z l s)*Y) =
      F z0*(t s*j*(X-Y))+(t s*Y)*(j*(F z0-F (z l s))+(j-J l s)*F (z l s)) by ring]
  exact (plus hX hZ).trans (by linarith only [hn.nn])

theorem Residual.mass (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j) :
    |t s*j*M sym (zz (b l) a₀ s) (t s*v) w -
      t s*J l s*M sym (z l s) (U l s) (W l s)| ≤ 2*10^14*tol := by
  obtain ⟨hu,hw⟩ := hp.rad ht hs hn
  have vu : |U l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ U l s from Real.sqrt_nonneg _)]; exact ht.U_upper hs
  have vw : |W l s| ≤ 1 := by rw [abs_of_nonneg (show 0 ≤ W l s from Real.sqrt_nonneg _)]; exact (ht.W_bounds hs).2
  have hU := weighted ht hs hn a3_size a4_size a5_size vu hu
  have hW := weighted ht hs hn a0_size a1_size a2_size vw hw
  cases sym <;> simp only [M,Bool.false_eq_true,if_false,if_true,Dyadic.ChordForm.H₁,Dyadic.ChordForm.H₂]
  · convert plus hU hW using 1
    · congr 1
      ring
    · ring
  · convert prod (by norm_num : |(2:ℝ)| ≤ 2) hU using 1
    · congr 1
      ring
    · ring

theorem Residual.point (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hd : |d| ≤ 1) (htol : tol ≤ 1/10^80)
    (ha : |a₀-a l| ≤ 10^4*tol) (hj : |j-JJ (b l) a₀ s| ≤ tol) :
    |r-d*density sym l s| ≤ 10^16*tol := by
  let z0 := zz (b l) a₀ s
  let z1 := z l s
  let m0 := t s*j*M sym z0 (t s*v) w
  let m1 := t s*J l s*M sym z1 (U l s) (W l s)
  let y := density sym l s
  have hn := near ht hs htol ha hj
  have hr : |z0^2*r-d*(6*(b l-a₀))*m0| ≤ tol := by
    convert hp.r_res using 1
    congr 1
    unfold z0 m0
    ring
  have hy : y*z1^2 = 6*(b l-a l)*m1 :=
    (eq_div_iff (pow_ne_zero 2 (ht.z_pos hs).ne')).mp (density_eq sym l s)
  have hsum : |z0+z1| ≤ 2 := abs_le.mpr ⟨by linarith only [hn.zmem.1,ht.z_pos hs],
    by linarith only [hn.zmem.2,ht.turn.2,(ht.z_bounds hs).2]⟩
  have h2 := prod (prod hd hn.width) (hp.mass ht hs hn)
  have h3 := prod (prod (prod hd (by norm_num : |(6:ℝ)| ≤ 6)) ha) (ht.M_weight sym hs)
  have h4 := prod (prod hd (ht.density_size sym hs)) (prod hn.zerr hsum)
  have hi : |z0^2*(r-d*y)| ≤ 10^15*tol := by
    rw [show z0^2*(r-d*y) = (z0^2*r-d*(6*(b l-a₀))*m0) + d*(6*(b l-a₀))*(m0-m1)
      - (d*6*(a₀-a l))*m1 - (d*y)*((z0-z1)*(z0+z1)) by linear_combination -d*hy]
    exact (minus (minus (plus hr h2) h3) h4).trans (by linarith only [hn.nn])
  rw [abs_mul,abs_of_nonneg (sq_nonneg z0)] at hi
  have hsq : 1/2 ≤ z0^2 := square_half hn.zmem.1
  linarith only [hi,mul_le_mul_of_nonneg_right hsq (abs_nonneg (r-d*y)),hn.nn]

#print axioms Residual.point
end
end PKChord
