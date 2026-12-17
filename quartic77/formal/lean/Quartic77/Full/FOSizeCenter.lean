import Quartic77.Full.FOSizeBase

/-! # Radius bounds at level zero for the dyadic projective panels -/
namespace Full77.Table.Box
open Level MidChord CertReal Set
set_option autoImplicit false

def rayPoly (T : Table.Box) : Poly.P :=
  [256^2+(T.lo+T.hi)^2, 2*(T.lo+T.hi)*(T.hi-T.lo), (T.hi-T.lo)^2]

def radiusPoly (T : Table.Box) : Poly.P :=
  Poly.plus [-(256^2*S)] (Poly.times T.rayPoly (T.L.headD []))

noncomputable section
variable (T : Table.Box) (j : ℝ)

private theorem ray_eval : Poly.ev T.rayPoly j = 256^2*(1+(T.real.t j)^2) := by
  simp only [rayPoly,Poly.ev,CertReal.Box.t,CertReal.Box.i,Table.Box.real,Int.cast_add,
    Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
  ring

private theorem level_zero (p : Rows) : val p j 0 = Poly.ev (p.headD []) j/S := by
  cases p <;> simp [val,eval,Poly.ev]

theorem radius_eval : Poly.ev T.radiusPoly j =
    256^2*S*(T.real.lam j 0*(1+(T.real.t j)^2)-1) := by
  rw [radiusPoly,Poly.ev_plus,Poly.ev_times,ray_eval]
  change _ = 256^2*S*(val T.L j 0*(1+(T.real.t j)^2)-1)
  rw [level_zero]
  simp only [Poly.ev,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_zero,add_zero]
  field_simp [Sp.ne']
  ring

variable {T j} {w : ℝ}

theorem center_size (hc : 50*Poly.wt T.radiusPoly ≤ 256^2*S) (hj : j ∈ span) :
    |T.real.lam j 0*(1+(T.real.t j)^2)-1| ≤ 2/100 := by
  have ha : 50*(Poly.wt T.radiusPoly:ℝ) ≤ 256^2*S := by exact_mod_cast hc
  have hb := Poly.bound T.radiusPoly (abs_le.mpr hj)
  have hS : 0 < 256^2*(S:ℝ) := mul_pos (by positivity) Sp
  rw [radius_eval,abs_mul,abs_of_pos hS] at hb
  apply le_of_mul_le_mul_left _ hS
  linarith only [ha,hb]

theorem radius_size (ho : T.real.Ordered) (hc : 50*Poly.wt T.radiusPoly ≤ 256^2*S)
    (hw' : 10^27*Level.wt (Level.dy T.L) ≤ S) (hj : j ∈ span) (hw : w ∈ wide) :
    T.real.lam j w*(1+(T.real.t j)^2) ∈ Icc (97/100:ℝ) (103/100) := by
  have ht := ho.t_mem hj
  have hr : |1+(T.real.t j)^2| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [ht.1,ht.2]
  have hd (x : ℝ) : HasDerivAt (T.real.lam j) (val (dy T.L) j x) x := val_dy _ _ _
  have he (x : ℝ) (hx : x ∈ wide) : |deriv (T.real.lam j) x| ≤ 1/10^27 := by
    rw [(hd x).deriv]
    exact ((major_D hw' (abs_le.mpr hj)).real_size hx).val
  have hab : |T.real.lam j w-T.real.lam j 0| ≤ (1/10^27)*|w-0| :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hd x).differentiableAt) he
      (convex_Icc _ _) (by norm_num [wide]) hw
  rw [sub_zero,abs_of_nonneg hw.1] at hab
  have hdif : |(T.real.lam j w-T.real.lam j 0)*(1+(T.real.t j)^2)| ≤ 1/100 := by
    rw [abs_mul]
    have hh := mul_le_mul (hab.trans (mul_le_of_le_one_right (by positivity) hw.2)) hr
      (abs_nonneg _) (by positivity)
    exact hh.trans (by norm_num)
  have hp := abs_le.mp hdif
  have hq := abs_le.mp (center_size hc hj)
  constructor <;> linarith only [hp.1,hp.2,hq.1,hq.2]

end
end Full77.Table.Box
