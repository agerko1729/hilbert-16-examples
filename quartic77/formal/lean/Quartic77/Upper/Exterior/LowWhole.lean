import Quartic77.Upper.Exterior.WholeWindow

/-! # Comparison with the smaller upper wall arc -/
namespace Peak77.Whole
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
variable {F : ℝ}
local notation "P" => PK77.Cert.Pair0.bracket

theorem below_large (hl : F ≤ low) : (1/10:ℝ)^3090 ≤ period (height F) := by
  apply le_trans _ (lower (height_pos F) (height_mono hl) ((pow_pos D_pos 2).trans_le low_sign))
  have he := (P).neg
  change 1*(PK77.tau (P).lo*Nominal.test true (PK77.upper.hi 0)) < -(1/10^82) at he
  have hu : PK77.tau (P).lo ≤ 1 := by linarith only [(P).good_lo.scale]
  have hv : 1/10^82 ≤ -Nominal.test true (PK77.upper.hi 0) := by
    have ha : 1/10^82 ≤ PK77.tau (P).lo * (-Nominal.test true (PK77.upper.hi 0)) := by linarith only [he]
    exact ha.trans (mul_le_of_le_one_left
      (nonneg_of_mul_nonneg_right ((by positivity : (0:ℝ) ≤ 1/10^82).trans ha) (PK77.tau_pos _)) hu)
  have hr := Scalar.launch_subset (PK77.upper.launch ⟨(PK77.upper.windows 0).2.1.le,le_rfl⟩)
  have hz : period (height low) = -scale low*Nominal.test true (PK77.upper.hi 0) := period_test hr
  calc
    _ ≤ (1/10:ℝ)^(3000+82) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    _ = D*(1/10^82) := by rw [D,pow_add,one_div_pow (10:ℝ) 82]
    _ ≤ scale low * (-Nominal.test true (PK77.upper.hi 0)) :=
      mul_le_mul (scale_ge low_bound) hv (by positivity) (scale_pos low).le
    _ = _ := by rw [hz,neg_mul,mul_neg]

end
end Peak77.Whole
