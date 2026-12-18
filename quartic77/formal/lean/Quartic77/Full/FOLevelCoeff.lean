import Quartic77.Full.FOLevel
import Quartic77.Full.FORays
import Quartic77.Flow.Bounds

/-! # Propagation of weighted majorants through real polynomial expressions -/
namespace Full77.Level
open Quartic77.Fixed CertReal
noncomputable section
set_option autoImplicit false

structure Weight where
  fn : ℝ → ℝ
  cost : ℚ
  proof : Major fn (cost:ℝ)

namespace Weight
def make {f : ℝ → ℝ} (m : ℚ) (h : Major f (m:ℝ)) : Weight := ⟨f,m,h⟩
def const {x : ℝ} (m : ℚ) (h : |x| ≤ (m:ℝ)) : Weight := make m (Major.const h)
def rat {x y : ℚ} (h : |x| ≤ y) : Weight := const y (x:=(x:ℝ)) (by exact_mod_cast h)
instance : OfNat Weight 0 where
  ofNat := const 0 (x:=(0:ℝ)) (by norm_num)
instance : OfNat Weight 1 where
  ofNat := const 1 (x:=(1:ℝ)) (by norm_num)
instance : OfNat Weight 2 where
  ofNat := const 2 (x:=(2:ℝ)) (by norm_num)
instance : OfNat Weight 5 where
  ofNat := const 5 (x:=(5:ℝ)) (by norm_num)
instance : Add Weight where
  add f g := ⟨fun x => f.fn x+g.fn x,f.cost+g.cost,by
    rw [Rat.cast_add]
    exact f.proof.add g.proof⟩
instance : Sub Weight where
  sub f g := ⟨fun x => f.fn x-g.fn x,f.cost+g.cost,by
    rw [Rat.cast_add]
    exact f.proof.sub g.proof⟩
instance : Mul Weight where
  mul f g := ⟨fun x => f.fn x*g.fn x,f.cost*g.cost,by
    rw [Rat.cast_mul]
    exact f.proof.mul g.proof⟩

def var : Weight := make (10^28) (f:=fun w => w) (by
  rw [Rat.cast_pow,Rat.cast_ofNat]
  exact Major.var)

theorem result (f : Weight) (h : f.cost ≤ 10^50) : Major f.fn (10^50) :=
  f.proof.mono (by exact_mod_cast h)

private theorem U_abs : |U0| ≤ 1 := by
  have h := J0_bounds.2
  unfold J0 at h
  rw [abs_le]
  constructor <;> nlinarith only [h,sq_nonneg W0]

private theorem W_abs : |W0| ≤ 1 := by
  have h := J0_bounds.2
  unfold J0 at h
  rw [abs_le]
  constructor <;> nlinarith only [h,sq_nonneg U0]

def fields : CertReal.Coeff Weight where
  m := const 3000 (x:=Chart.m) (by rw [Rat.cast_ofNat,abs_of_pos Chart.m_pos]; linarith only [Chart.m_bounds.2])
  nu := const 1 (x:=Chart.m⁻¹) (by
    rw [Rat.cast_one,abs_of_pos (inv_pos.mpr Chart.m_pos),←one_div,div_le_iff₀ Chart.m_pos]
    linarith only [Chart.m_bounds.1])
  scale := const 1 (x:=4*a^2) (by
    rw [Rat.cast_one,abs_of_nonneg (by positivity)]
    norm_num [a])
  U0 := const 1 (x:=U0) (by simpa only [Rat.cast_one] using U_abs)
  W0 := const 1 (x:=W0) (by simpa only [Rat.cast_one] using W_abs)
  p := rat Data.p_size
  q := rat Data.q_size
  c := rat Data.c_size
  e := rat Data.e_size
  d := const 1 (x:=d) (by rw [Rat.cast_one,abs_le]; constructor <;> linarith only [d_bounds.1,d_bounds.2])
  gamma := rat Data.gamma_size
  g := rat Data.g_size
  a0 := rat Data.a0_size
  a1 := rat Data.a1_size
  a2 := rat Data.a2_size
  a3 := rat Data.a3_size
  a4 := rat Data.a4_size
  a5 := rat Data.a5_size
  t0 := rat Data.t0_size
  t1 := rat Data.t1_size
  t3 := rat Data.t3_size
  t5 := rat Data.t5_size
  uU := rat Data.uU_size
  uW := rat Data.uW_size
  r0 := rat Data.correction_sizes.1
  r1 := rat Data.correction_sizes.2.1
  r2 := rat Data.correction_sizes.2.2.1
  s0 := rat Data.correction_sizes.2.2.2.1
  s1 := rat Data.correction_sizes.2.2.2.2.1
  s2 := rat Data.correction_sizes.2.2.2.2.2

end Weight
end
end Full77.Level
