import Quartic75.Exterior.EPPhysicalPolar

/-! # The outer half of the section on the line U = 0 -/
namespace Peak75.Physical
open Quartic75 Dynamics Set
noncomputable section
set_option autoImplicit false
variable {j : Bool} {s r : ℝ}

theorem X_zero (j : Bool) (r : ℝ) : X j true 0 r = 0 := by
  cases j <;> simp [X,U,Y,z,(stretch_pos 1).ne']

theorem Xr_zero (j : Bool) (r : ℝ) : Xr j true 0 r = 0 := by
  cases j <;> simp [Xr,Uv,Y,z,(stretch_pos 1).ne']

theorem radial_zero (j : Bool) (r : ℝ) :
    radial j 0 r = (e*Wv j (V 0 r) 0, c*Wv j (V 0 r) 0) := by
  simp only [radial,push,Real.cos_zero,X_zero,Xr_zero,mul_zero,mul_one,add_zero,zero_add]

def sectionZ (j : Bool) (r : ℝ) := 1/Aux.L (cart j 0 r).2
def direction : Plane := (-e*d/c,1)
def lineFor (j : Bool) (r : ℝ → ℝ) : Line := ⟨(e/c,0),direction,sectionZ j ∘ r⟩

theorem sectionZ_smooth (ht : On j 0 r) : ContDiffAt ℝ 1 (sectionZ j) r := by
  have hc : ContDiffAt ℝ 1 (fun t : ℝ => (V 0 t,X j true 0 t)) r := by
    simp only [X_zero,V]
    fun_prop
  have hw := ((Coords.W_smooth ht).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp r hc
  have hd : ContDiffAt ℝ 1 (fun t => Aux.L (cart j 0 t).2) r :=
    ((contDiffAt_const.mul hc.snd).add (contDiffAt_const.mul hw)).add contDiffAt_const
  exact contDiffAt_const.div hd (L_ne ht)

theorem sectionZ_regular (ht : On j 0 r) : deriv (sectionZ j) r ≠ 0 := by
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := cart j 0 r)).comp_hasDerivAt r (radial_D ht)
  have hl : HasDerivAt (fun t => Aux.L (cart j 0 t).2) (radial j 0 r).2 r := hy.add_const _
  have hd : HasDerivAt (sectionZ j) (-(radial j 0 r).2/(Aux.L (cart j 0 r).2)^2) r := by
    apply ((hasDerivAt_const r (1:ℝ)).div hl (L_ne ht)).congr_deriv
    simp
  have hv := Wv_ne ht
  rw [X_zero] at hv
  rw [hd.deriv,radial_zero]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero Coords.c_pos.ne' hv)) (pow_ne_zero _ (L_ne ht))

theorem zero_line (j : Bool) (r : ℝ) :
    c*(cart j 0 r).1 = e*(Aux.L (cart j 0 r).2-d) := by
  simp only [cart,X_zero,point,mul_zero,zero_add,Aux.L]
  change c*(e*_) = e*(c*_+d-d)
  ring

theorem mark {f : ℝ → ℝ} {x : ℝ} (ht : On j 0 (f x)) :
    (lineFor j f).mark x = location j 0 (f x) := by
  have hc := Coords.c_pos.ne'
  have hl := L_ne ht
  ext
  · change e/c + 1/Aux.L (cart j 0 (f x)).2 * (-e*d/c) =
      (cart j 0 (f x)).1 / Aux.L (cart j 0 (f x)).2
    field_simp
    linarith only [zero_line j (f x)]
  · change 0 + sectionZ j (f x) * 1 = sectionZ j (f x)
    ring

theorem X_zero_iff (ht : On j s r) : X j true s r = 0 ↔ Y s r = 1 := by
  cases j
  · have hv : 0 < V s r-u0 := lt_of_lt_of_le (by norm_num) (Coords.v_gap ht.1.le)
    change (V s r-u0)*(stretch true (Y s r)/stretch true 1-1) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right hv.ne',sub_eq_zero,div_eq_iff (stretch_pos 1).ne',one_mul]
    exact stretch_mono.injective.eq_iff
  · change 1 - Y s r = 0 ↔ _
    rw [sub_eq_zero,eq_comm]

theorem recover {θ t : ℝ} (hr : On j s r) (ht : On j θ t)
    (he : location j s r = location j θ t) :
    V s r = V θ t ∧ X j true s r = X j true θ t := by
  have hc := congrArg Aux.toPlane he
  simp only [location,Aux.to_from _ (L_ne hr),Aux.to_from _ (L_ne ht)] at hc
  have hu := congrArg (fun p : Plane => Aux.U p.1 p.2) hc
  have hk := congrArg (fun p : Plane => Chart.K p.1 p.2) hc
  simp only [cart,Coords.Uid] at hu
  simp only [cart,K_eq hr,K_eq ht,neg_inj,k,sub_left_inj] at hk
  have hd := mul_left_cancel₀ Coords.a_pos.ne' hk
  refine ⟨?_,hu⟩
  nlinarith only [hd,hr.1,ht.1,vmin_bounds.1]

theorem avoids {t : ℝ} (hs : s ∈ Ioo 0 (2*Real.pi)) (hr : On j s r) (ht : On j 0 t)
    (hrp : 0 < r) (htp : 0 < t) : location j s r ≠ location j 0 t := by
  intro he
  obtain ⟨hv,hx⟩ := recover hr ht he
  rw [X_zero,X_zero_iff hr,Y] at hx
  have hz : r*Real.sin s = 0 := by linarith only [hx]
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
  let x := (cart j 0 r).1
  let y := (cart j 0 r).2
  have hz : e*Aux.alphaX x y + c*Aux.alphaY x y ≠ 0 := by
    rw [form,Aux.alpha_linear,radial_zero] at hf
    have he : 0 < Wv j (V 0 r) 0*(e*Aux.alphaX x y + c*Aux.alphaY x y) := by
      dsimp only [x,y]
      linarith only [hf]
    exact right_ne_zero_of_mul he.ne'
  have hl : Aux.L y ≠ 0 := L_ne ht
  have hc := Coords.c_pos.ne'
  have he : wedge (field (location j 0 r)) direction =
      -(1/Aux.L y)^4 * (Aux.L y/c) * (e*Aux.alphaX x y+c*Aux.alphaY x y) := by
    rw [location,field_from _ hl]
    dsimp only [wedge,direction]
    change (1/Aux.L y)^4*(-x*Aux.alphaX x y-Aux.L y*Aux.alphaY x y)*1 -
      (1/Aux.L y)^4*(-Aux.alphaX x y)*(-e*d/c) = _
    have h : c*x = e*(Aux.L y-d) := zero_line j r
    field_simp
    linear_combination -Aux.alphaX x y*h
  rw [he]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (one_div_ne_zero hl)))
    (div_ne_zero hl hc)) hz

#print axioms avoids
#print axioms transverse
end
end Peak75.Physical
