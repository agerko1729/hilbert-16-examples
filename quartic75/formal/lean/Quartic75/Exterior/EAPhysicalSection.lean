import Quartic75.Exterior.EAPhysicalPolar

/-! # The outer half of the section on the line X = 0 -/
namespace Annular75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

theorem X_zero (j : Bool) (r : ℝ) : X j true 0 r = 0 := by simp [X,Y,Fan.zero]

theorem Xr_zero (j : Bool) (r : ℝ) : Xr j true 0 r = 0 := by simp [Xr]

private theorem sgn_ne (j : Bool) : sgn j ≠ 0 := by cases j <;> norm_num [sgn]

theorem radial_zero (ht : On j 0 r) :
    radial j 0 r = (0, -(d1 (lam j) (V 0 r) 0*sgn j)) := by
  obtain ⟨hx,hy⟩ := firsts (j:=j) (u:=0) (tile_strip ht)
  simp [radial,push,X_zero,Xr_zero,hx,hy,nx,ny]

def sectionZ (j : Bool) (r : ℝ) := 1/Aux.L (cart j 0 r).2
def direction : Plane := (0,1)
def lineFor (j : Bool) (r : ℝ → ℝ) : Line := ⟨0,direction,sectionZ j ∘ r⟩

theorem sectionZ_smooth (ht : On j 0 r) : ContDiffAt ℝ 1 (sectionZ j) r := by
  have hc : ContDiffAt ℝ 1 (fun t : ℝ => (V 0 t,X j true 0 t)) r := by
    simp only [X_zero,V]
    fun_prop
  have hd : ContDiffAt ℝ 1 (fun t => Aux.L (cart j 0 t).2) r :=
    (((y_smooth ht).of_le (by norm_num)).comp r hc).add contDiffAt_const
  exact contDiffAt_const.div hd (L_ne ht)

theorem sectionZ_regular (ht : On j 0 r) : deriv (sectionZ j) r ≠ 0 := by
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := cart j 0 r)).comp_hasDerivAt r (radial_D ht)
  have hl : HasDerivAt (fun t => Aux.L (cart j 0 t).2) (radial j 0 r).2 r := hy.add_const _
  have hd : HasDerivAt (sectionZ j) (-(radial j 0 r).2/(Aux.L (cart j 0 r).2)^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div hl (L_ne ht)).congr_deriv
    simp
  have hv := (lam_neg (j:=j) (u:=0) (tile_strip ht)).ne
  rw [hd.deriv,radial_zero ht]
  simp only [neg_neg]
  exact div_ne_zero (mul_ne_zero hv (sgn_ne j)) (pow_ne_zero _ (L_ne ht))

theorem zero_line (j : Bool) (r : ℝ) : (cart j 0 r).1 = 0 := by
  simp [cart,X_zero,point,nx]

theorem mark {f : ℝ → ℝ} {x : ℝ} (_ht : On j 0 (f x)) :
    (lineFor j f).mark x = location j 0 (f x) := by
  ext
  · change 0 + _*0 = (cart j 0 (f x)).1 / Aux.L (cart j 0 (f x)).2
    rw [mul_zero,add_zero,zero_line,zero_div]
  · change 0 + sectionZ j (f x) * 1 = sectionZ j (f x)
    ring

theorem X_of_line (ht : On j s r) (he : (cart j s r).1 = 0) : X j true s r = 0 := by
  have hp : 0 < lam j (V s r) (X j true s r) :=
    lt_of_lt_of_le (by norm_num) (Coords.lam_bounds (tile_strip ht)).1
  change lam j (V s r) (X j true s r) * nx j (X j true s r) = 0 at he
  have h := (mul_eq_zero.mp he).resolve_left hp.ne'
  have hd : 1+(X j true s r)^2 ≠ 0 := by positivity
  rw [nx,div_eq_iff hd,zero_mul,mul_eq_zero,or_iff_right (sgn_ne j)] at h
  linarith only [h]

theorem avoids {t : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : On j s r) (ht : On j 0 t)
    (hrp : 0 < r) (htp : 0 < t) : location j s r ≠ location j 0 t := by
  intro he
  have hc := congrArg Aux.toPlane he
  simp only [location,Aux.to_from _ (L_ne hr),Aux.to_from _ (L_ne ht)] at hc
  have hx := X_of_line hr ((congrArg Prod.fst hc).trans (zero_line j t))
  have hq := congrArg (fun p : Plane => Chart.Q p.1 p.2) hc
  simp only [cart,Q_eq hr,Q_eq ht] at hq
  rw [hx,X_zero] at hq
  have hv := (Z_mono j 0).injective hq
  have hz : r*Real.sin s = 0 := Fan.mono.injective (hx.trans (Fan.zero true).symm)
  have hs' := (mul_eq_zero.mp hz).resolve_left hrp.ne'
  have hp : s = Real.pi := by
    rcases lt_trichotomy s Real.pi with h | h | h
    · exact ((Real.sin_pos_of_pos_of_lt_pi hs.1 h).ne' hs').elim
    · exact h
    · have hl := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [hs.2])
      rw [Real.sin_sub_pi, hs', neg_zero] at hl
      exact (lt_irrefl _ hl).elim
  simp only [V,hp,Real.cos_zero,Real.cos_pi,mul_neg_one,mul_one] at hv
  linarith only [hv,hrp,htp]

theorem transverse (ht : On j 0 r) (hf : 0 < form (cart j 0 r) (radial j 0 r)) :
    wedge (field (location j 0 r)) direction ≠ 0 := by
  have hl := L_ne ht
  have hx := zero_line j r
  have ha : Aux.alphaY (cart j 0 r).1 (cart j 0 r).2 ≠ 0 := by
    intro he
    rw [form,Aux.alpha_linear,he,radial_zero ht] at hf
    simp at hf
  rw [location,field_from _ hl]
  have hid : ∀ b c l : ℝ, wedge
      ((1/l)^4*(-0*b-l*c),(1/l)^4*(-b)) direction = -(1/l)^4*l*c := by
    intros
    unfold wedge direction
    ring
  rw [hx,hid]
  rw [hx] at ha
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (one_div_ne_zero hl))) hl) ha

#print axioms avoids
#print axioms transverse
end
end Annular75.Physical
