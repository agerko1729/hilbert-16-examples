import Quartic75.Exterior.EARadialTwin
import Quartic75.Exterior.EAFormCtrl
import Quartic75.Exterior.EAEnergy

/-! # Angular and radial components along two neighboring annular rays -/
namespace Annular75
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "δ" => G^26*tiny

def ar (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*(-cos s) +
  d2 (B j b) (V s r) (X j b s r)*Xr j b s r + depthY b (Y s r)*sin s

def az (j b : Bool) (s r : ℝ) :=
  d1 (B j b) (V s r) (X j b s r)*(r*sin s) +
  d2 (B j b) (V s r) (X j b s r)*Xs j b s r + depthY b (Y s r)*(r*cos s)

structure Components (j : Bool) (s x y : ℝ) : Prop where
  ar' : Twin fine (G^27) (fun b => ar j b s) x y
  az' : Twin fine (G^27) (fun b => az j b s) x y
  pr : Twin fine (G^27) (fun b => rad j b s) x y
  wz : Twin fine (G^27) (fun b => ang j b s) x y

variable {x y s : ℝ} {j : Bool}

private theorem grow {f : FN₁} {a : ℝ} (h : Twin δ a f x y) (ha : a ≤ 10^52) :
    Twin fine (G^1) f x y :=
  (h.enlarge fine_large).mono fine_nonneg (by rw [pow_one];exact ha.trans (G_ge 52 (by decide)))

private theorem dot {p q u v : FN₁}
    (hp : Twin fine (G^21) p x y) (hq : Twin fine (G^21) q x y)
    (hu : Twin fine (G^1) u x y) (hv : Twin fine (G^1) v x y) :
    Twin fine (G^24) (fun b t => p b t*u b t+q b t*v b t) x y :=
  (hp.annul_mul hu).annul_add (hq.annul_mul hv)

theorem components (g : Radial.Pieces s x y)
    (ht : tile j (V s x) (X j true s x)) (ht' : tile j (V s y) (X j false s y)) :
    Components j s x y := by
  have bx := (Energy.ctrl1 j).angular g.v (g.coord j) ht ht'
  have bu := (Energy.ctrl2 j).angular g.v (g.coord j) ht ht'
  have formV := (P_ctrl j).angular g.v (g.coord j) ht ht'
  have formU := (T_ctrl j).angular g.v (g.coord j) ht ht'
  have vr := grow g.v' (by norm_num)
  have va := grow g.vs (by norm_num)
  have xr := grow (g.xr j) le_rfl
  have xa := grow (g.xs j) le_rfl
  have dr := grow g.dep le_rfl
  have yr := grow g.y' (by norm_num)
  have ya := grow g.ys (by norm_num)
  exact ⟨((dot bx bu vr xr).annul_add (dr.annul_mul yr)).mono fine_nonneg (G_mono (by decide)),
    ((dot bx bu va xa).annul_add (dr.annul_mul ya)).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU vr xr).mono fine_nonneg (G_mono (by decide)),
    (dot formV formU va xa).mono fine_nonneg (G_mono (by decide))⟩

theorem rate_bound : Twin fine (G^0) (fun b _ => rate b) x y := by
  rw [pow_zero]
  exact (Radial.rate_bound Ctrl.rate).enlarge fine_large

#print axioms components
end
end Annular75
