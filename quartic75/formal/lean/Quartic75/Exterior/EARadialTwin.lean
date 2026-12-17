import Quartic75.Exterior.EAThetaBase
import Quartic75.Exterior.EATile
import Quartic75.Exterior.EAFanTwin
import Quartic75.Exterior.EAAngular

/-! # Comparing the angular coordinates at two nearby radii -/
namespace Annular75
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "δ" => G^26*tiny
private theorem he : 0 ≤ δ := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le

namespace Radial
variable {x y s : ℝ}

theorem rate_bound {f : Bool → ℝ} (hq : Ctrl false (fun b _ _ => f b) tiny) :
    Twin δ 1 (fun b _ => f b) x y := by
  have ht := tile_base false
  have h : PairBound tiny tiny (f true) (f false) := by
    simpa only [sub_self,abs_zero,add_zero] using hq.val.pair true false ht ht
  apply Cap75.Twin.constant he
  exact (h.enlarge (le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one))).mono he
    (tiny_small.trans (by norm_num))

structure Pieces (s x y : ℝ) : Prop where
  v : Twin δ (10^2) (fun _ r => V s r) x y
  v' : Twin δ 1 (fun _ _ => -cos s) x y
  vs : Twin δ (10^3) (fun _ r => r*sin s) x y
  y' : Twin δ 1 (fun _ _ => sin s) x y
  ys : Twin δ (10^3) (fun _ r => r*cos s) x y
  fold : Fan.Parts δ (sin s) x y

theorem pieces (hx : |x| ≤ 19) (hy : |y| ≤ 19) (hxy : |x-y| ≤ δ) : Pieces s x y := by
  have hu := abs_sin_le_one s
  have hv := abs_cos_le_one s
  have hn : |-cos s| ≤ 1 := by rwa [abs_neg]
  have hr := coord_twin (v:=0) (by norm_num : |(1:ℝ)| ≤ 1) (by norm_num) hx hy hxy
  simp only [mul_one,zero_add] at hr
  have hs := Cap75.Twin.const (x:=x) (y:=y) he hu
  have hc := Cap75.Twin.const (x:=x) (y:=y) he hv
  refine ⟨?_,hc.neg,(hr.mul hs he).mono he (by norm_num),hs,(hr.mul hc he).mono he (by norm_num),
    Fan.parts hu hx hy hxy (le_mul_of_one_le_left tiny_pos.le (one_le_pow₀ G_one))⟩
  simpa only [V,sub_eq_add_neg,mul_neg] using coord_twin (v:=w0) hn (by norm_num [w0]) hx hy hxy

namespace Pieces
variable (h : Pieces s x y)
include h

theorem coord (j : Bool) : Twin δ (10^52) (fun b r => X j b s r) x y :=
  h.fold.coord.mono he (by norm_num)
theorem dep : Twin δ (10^52) (fun b r => depthY b (Y s r)) x y :=
  h.fold.wall.mono he (by norm_num)
theorem xr (j : Bool) : Twin δ (10^52) (fun b r => Xr j b s r) x y :=
  (h.fold.slope.mul h.y' he).mono he (by norm_num)
theorem xs (j : Bool) : Twin δ (10^52) (fun b r => Xs j b s r) x y :=
  (h.fold.slope.mul h.ys he).mono he (by norm_num)
end Pieces
end Radial
end
end Annular75
