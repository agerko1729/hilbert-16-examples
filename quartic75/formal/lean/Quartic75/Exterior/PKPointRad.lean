import Quartic75.Exterior.PKPointBase

/-!
# Weighted error of a radical

The factor t = s(1-s) from the Jacobian absorbs the possible
loss in recovering a radical from its square at either turn.
-/
namespace PKChord
noncomputable section
open Quartic75 Set LateChord.ArcSize
open Dyadic.ChordForm (delta delta_pos)
set_option autoImplicit false
local notation "I" => Icc (0:ℝ) 1
variable {l a₀ tol s d j v w r : ℝ} {sym : Bool}

private theorem radical {X Y : ℝ} (hs : s ∈ I) (hn : 0 ≤ X) (hy : 1/100*t s ≤ Y)
    (hr : |j*delta*(X^2-Y^2)| ≤ 3*10^8*tol) :
    |t s*j*(X-Y)| ≤ 3*10^9*tol := by
  have he : 0 ≤ X+Y := by linarith only [hn,hy,t_nn hs]
  have ht : t s ≤ 10*delta*(X+Y) := by
    linarith only [hy,hn,mul_le_mul_of_nonneg_right delta_range.1.le he]
  have ha := mul_le_mul_of_nonneg_right ht (abs_nonneg (j*(X-Y)))
  rw [show j*delta*(X^2-Y^2) = (delta*(X+Y))*(j*(X-Y)) by ring,abs_mul,
    abs_of_nonneg (mul_nonneg delta_pos.le he)] at hr
  rw [mul_assoc,abs_mul,abs_of_nonneg (t_nn hs)]
  linarith only [ha,hr]

theorem Residual.rad (hp : Residual l a₀ tol sym s d j v w r)
    (ht : Good l) (hs : s ∈ I) (hn : Near l a₀ tol s j) :
    |t s*j*(t s*v-U l s)| ≤ 3*10^9*tol ∧ |t s*j*(w-W l s)| ≤ 3*10^9*tol := by
  let z0 := zz (b l) a₀ s
  have hk : |k l s| ≤ 2 := by rw [abs_of_pos (k_pos l s)]; linarith only [ht.k_bound hs]
  have hg : J l s*k l s = tau l := mul_div_cancel₀ _ (J_pos l s).ne'
  have hu := (eq_div_iff delta_pos.ne').mp (ht.U_sq hs)
  have hw := (eq_div_iff delta_pos.ne').mp (ht.W_sq hs)
  unfold D at hu
  have ha : |q| ≤ 13 := abs_le.mpr ⟨by linarith only [Chart.q_bounds.1],by linarith only [Chart.q_bounds.2]⟩
  have hb : |p| ≤ 13 := abs_le.mpr ⟨by linarith only [Chart.p_bounds.1],by linarith only [Chart.p_bounds.2]⟩
  have hq := prod (prod hn.jsize ha) hn.zerr
  have hv := prod (prod hn.jsize hb) hn.zerr
  have hh := prod hn.jerr hk
  constructor
  · apply radical hs (mul_nonneg (t_nn hs) hp.v_pos) (ht.U_lower hs)
    have he : j*delta*((t s*v)^2-(U l s)^2) =
        (j*(delta*(t s)^2*v^2-q*(1-z0)+1)+tau l)-j*q*(z0-z l s)+(j-J l s)*k l s := by
      linear_combination -j*hu+hg
    rw [he]
    exact (plus (minus hp.v_res hq) hh).trans (by linarith only [hn.nn])
  · apply radical hs hp.w_pos (by linarith only [t_bound s,(ht.W_bounds hs).1])
    have he : j*delta*(w^2-(W l s)^2) =
        (j*(delta*w^2-1+p-p*z0)-tau l)+j*p*(z0-z l s)-(j-J l s)*k l s := by
      linear_combination -j*hw-hg
    rw [he]
    exact (minus (plus hp.w_res hv) hh).trans (by linarith only [hn.nn])

end
end PKChord
