import Quartic75.Exterior.EPThetaBase
import Quartic75.Exterior.EPCoordsBase
import Quartic75.Exterior.EPLines
import Quartic75.Exterior.EPAngular

/-! # Comparing the angular coordinates at two nearby radii -/
namespace Peak75
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "δ" => G^26*tiny
private theorem he : 0 ≤ δ := mul_nonneg (pow_nonneg G_pos.le _) tiny_pos.le

namespace Radial
variable {x y s : ℝ}

theorem factor : Twin δ (10^5) (fun b _ => (stretch b 1)⁻¹) x y := by
  have h := (stretch_twin (v:=1) (u:=0) (x:=0) (y:=0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simpa using he)).val
  simp only [mul_zero,add_zero] at h
  have hi := h.inv he (show (0:ℝ)<2 by norm_num) (Coords.stretch_one true).1 (Coords.stretch_one false).1
  exact Cap75.Twin.constant he (hi.mono he (by norm_num))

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
  v' : Twin δ 1 (fun _ _ => cos s) x y
  vs : Twin δ (10^3) (fun _ r => -r*sin s) x y
  yval : Twin δ (10^2) (fun _ r => Y s r) x y
  y' : Twin δ 1 (fun _ _ => sin s) x y
  ys : Twin δ (10^3) (fun _ r => r*cos s) x y
  st : Twin δ (10^4) (fun b r => stretch b (Y s r)) x y
  sd : Twin δ (10^4) (fun b r => deriv (stretch b) (Y s r)) x y

theorem pieces (hx : |x| ≤ 19) (hy : |y| ≤ 19) (hxy : |x-y| ≤ δ) : Pieces s x y := by
  have hu := abs_sin_le_one s
  have hv := abs_cos_le_one s
  have h0 : |(1:ℝ)| ≤ 1 := by norm_num
  have hr := coord_twin (v:=0) h0 (by norm_num) hx hy hxy
  simp only [mul_one,zero_add] at hr
  have hs := Cap75.Twin.const (x:=x) (y:=y) he hu
  have hc := Cap75.Twin.const (x:=x) (y:=y) he hv
  exact ⟨coord_twin hv (by norm_num [v0]) hx hy hxy,hc,(hr.neg.mul hs he).mono he (by norm_num),
    coord_twin hu h0 hx hy hxy,hs,(hr.mul hc he).mono he (by norm_num),
    stretch_twin hu h0 hx hy hxy,stretchD_twin hu h0 hx hy hxy⟩

namespace Pieces
variable (h : Pieces s x y)
include h

private theorem offset : Twin δ (10^3) (fun _ r => V s r-u0) x y := by
  have hu : |u0| ≤ 1 := abs_le.mpr ⟨by linarith only [u0_bounds.1],by linarith only [u0_bounds.2]⟩
  exact (h.v.sub (Cap75.Twin.const he hu)).mono he (by norm_num)

private theorem ratio : Twin δ (10^10) (fun b r => z b (Y s r)-1) x y := by
  simp only [z,div_eq_mul_inv]
  have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(1:ℝ)| ≤ 1 by norm_num)
  exact ((h.st.mul factor he).sub h1).mono he (by norm_num)

theorem coord (j : Bool) : Twin δ (10^22) (fun b r => X j b s r) x y := by
  cases j
  · exact (h.offset.mul h.ratio he).mono he (by norm_num)
  · have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(1:ℝ)| ≤ 1 by norm_num)
    exact (h1.sub h.yval).mono he (by norm_num)

theorem uv (j : Bool) : Twin δ (10^10) (fun b r => Uv j b (Y s r)) x y := by
  cases j
  · exact h.ratio
  · exact Cap75.Twin.const he (by norm_num : |(0:ℝ)| ≤ 10^10)

theorem uy (j : Bool) : Twin δ (10^14) (fun b r => Uy j b (V s r) (Y s r)) x y := by
  cases j
  · simp only [Uy,Bool.false_eq_true,↓reduceIte,div_eq_mul_inv]
    exact (h.offset.mul (h.sd.mul factor he) he).mono he (by norm_num)
  · exact Cap75.Twin.const he (by norm_num : |(-1:ℝ)| ≤ 10^14)

theorem dep (j : Bool) : Twin δ (10^22) (fun b r => depthY j b (Y s r)) x y := by
  cases j
  · simp only [depthY,Bool.false_eq_true,↓reduceIte,pow_two]
    have h1 := Cap75.Twin.const (x:=x) (y:=y) he (show |(3:ℝ)| ≤ 3 by norm_num)
    exact (h.sd.sub ((h1.mul (h.yval.mul h.yval he) he).add (rate_bound Ctrl.ep))).mono he (by norm_num)
  · exact Cap75.Twin.const he (by norm_num : |(0:ℝ)| ≤ 10^22)

theorem xr (j : Bool) : Twin δ (10^22) (fun b r => Xr j b s r) x y :=
  (((h.uv j).mul h.v' he).add ((h.uy j).mul h.y' he)).mono he (by norm_num)
theorem xs (j : Bool) : Twin δ (10^22) (fun b r => Xs j b s r) x y :=
  (((h.uv j).mul h.vs he).add ((h.uy j).mul h.ys he)).mono he (by norm_num)
end Pieces
end Radial
end
end Peak75
