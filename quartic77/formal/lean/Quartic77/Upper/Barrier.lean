import Quartic77.Upper.Chart

/-! A polynomial barrier excludes the line Z = 0 and gives a common disk in the auxiliary chart. -/
namespace Quartic77.Upper
open Fixed Quartic75.Dynamics Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "v" => Concrete.system
variable {P : Plane} {w : ℝ → Plane} {s c t : ℝ}

def wall (s : ℝ) (P : Plane) := (1+s*P.1)*(R P.1 P.2-2*P.2^2)-P.2^2
def score (s : ℝ) (P : Plane) := (1+s*P.1)*(rad (xy P)-2)-1
def blocked (s : ℝ) : Set Plane := {P | 0 ≤ s*P.1 ∧ 0 ≤ wall s P}

theorem wall_cont (s : ℝ) : Continuous (wall s) := by unfold wall R Y;fun_prop

theorem blocked_closed (s : ℝ) : IsClosed (blocked s) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_fst)).inter
    (isClosed_le continuous_const (wall_cont s))

theorem wall_score (hz : P.2 ≠ 0) (s : ℝ) : wall s P = P.2^2*score s P := by
  unfold wall score
  rw [Rsq hz];ring

theorem blocked_large (h : P ∈ blocked s) : 2*P.2^2 ≤ R P.1 P.2 := by
  have ht := h.2
  unfold wall at ht
  have hu := nonneg_of_mul_nonneg_right (le_trans (sq_nonneg P.2) (sub_nonneg.mp ht))
    (show 0 < 1+s*P.1 by linarith only [h.1])
  linarith only [hu]

theorem horizontal {s : ℝ} (hs : s^2=1) (h : HasDerivAt w (-s • v P) t) :
    HasDerivAt (fun i => s*(w i).1) (-(v P).1) t := by
  apply ((first_der h).const_mul s).congr_deriv
  change s*(-s*(v P).1) = _
  linear_combination -(v P).1*hs

theorem radius_speed {s : ℝ} (h : HasDerivAt w (-s • v P) t) (ht : w t=P) (hz : P.2 ≠ 0) :
    HasDerivAt (fun i => rad (xy (w i)))
      (2*s*P.2^2*((xy P).1*Fixed.Aux.alphaY (xy P).1 (xy P).2 - (xy P).2*Fixed.Aux.alphaX (xy P).1 (xy P).2)) t := by
  apply (radius_der (projected h ht hz) (congrArg xy ht)).congr_deriv
  change 2*((xy P).1*((-s*P.2^2)*(-_))+(xy P).2*((-s*P.2^2)*_))=_
  dsimp only [flow]
  ring

theorem boundary_rise (hs : s^2=1) (hp : P ∈ blocked s) (hb : wall s P = 0)
    (da : HasDerivAt w (-s • v P) 0) (ha : w 0 = P) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ wall s (w t) := by
  let B := 1+s*P.1
  have Bhi : 1 ≤ B := by unfold B; linarith only [hp.1]
  have Bh : 0 < B := by linarith only [Bhi]
  have hz : P.2 ≠ 0 := by
    intro h
    change B*(R P.1 P.2-2*P.2^2)-P.2^2=0 at hb
    have r : 0 < R P.1 P.2 := by rw [R,Y,h];nlinarith only [sq_nonneg P.1]
    have b := mul_pos Bh r
    rw [h] at hb b
    linarith only [hb,b]
  have e : score s P = 0 := by
    rw [wall_score hz] at hb
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 2 hz)
  let x := (xy P).1
  let y := (xy P).2
  let C := x*Fixed.Aux.alphaY x y-y*Fixed.Aux.alphaX x y
  have eq : B*(rad (xy P)-2)=1 := sub_eq_zero.mp e
  have hr : 2 ≤ rad (xy P) := sub_nonneg.mp (nonneg_of_mul_nonneg_right (by rw [eq]; norm_num) Bh)
  have bsmall := mul_le_mul_of_nonneg_right Bhi (sub_nonneg.mpr hr)
  have disk : Disk x y := show rad (xy P) ≤ 3 by linarith only [eq,bsmall]
  have cut : 0 ≤ s*(x/Fixed.Aux.L y) := by rw [xl hz];exact hp.1
  have q : -8/100 ≤ s*C := disk.turn_lower hs hr cut
  have t : B = P.2*(Fixed.Aux.L y+s*x) := by
    unfold B
    linear_combination -(lpos hz) - s*(xpos hz)
  have hD : B^2*P.2^2 ≤ 10*P.2^4 := by
    rw [t]
    nlinarith only [mul_le_mul_of_nonneg_left (disk.span hs) (show 0 ≤ P.2^4 by positivity)]
  have hX : (v P).1 < -2*P.2^4 := by
    have hY : (v P).1 < -(R P.1 P.2)^2/2 := large_speed (blocked_large hp)
    have hZ := pow_le_pow_left₀ (show 0 ≤ 2*P.2^2 by positivity) (blocked_large hp) 2
    nlinarith only [hZ,hY]
  let V := -(v P).1*(rad (xy P)-2)+B*(2*s*P.2^2*C)
  have Vb : B*V = -(v P).1 + 2*B^2*P.2^2*(s*C) := by
    unfold V
    linear_combination -(v P).1*eq
  have Vp : 0 < V := by
    apply pos_of_mul_pos_right _ Bh.le
    rw [Vb]
    have u := mul_le_mul_of_nonneg_left q (show 0 ≤ B^2 * P.2^2 by positivity)
    linarith only [u,hD,hX,show 0 ≤ P.2^4 by positivity]
  have hw : HasDerivAt (fun i => score s (w i)) V 0 := by
    apply ((((horizontal hs da).const_add 1).mul ((radius_speed da ha hz).sub_const 2)).sub_const 1).congr_deriv
    rw [ha]
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), (w t).2 ≠ 0 :=
    (second_der da).continuousAt.eventually_ne (by rw [ha];exact hz)
  filter_upwards [rises hw Vp, hh.filter_mono nhdsWithin_le_nhds] with i hi hn
  rw [ha,e] at hi
  rw [wall_score hn]
  exact mul_nonneg (sq_nonneg _) hi.le

theorem avoids {Γ : Set Plane} (h : PeriodicOrbit v Γ) (hs : s^2=1) : Disjoint Γ (blocked s) := by
  apply excludes h (blocked_closed s) (f:=fun P => s*P.1) (by fun_prop)
  intro P hp hb
  obtain ⟨w,ha,hr,da⟩ := path_through h hp (-s)
  have hv : 0 < -(v P).1 := by
    have hx : (v P).1 < -(R P.1 P.2)^2/2 := large_speed (blocked_large hb)
    linarith only [hx,sq_nonneg (R P.1 P.2)]
  have rise := rises (horizontal hs da) hv
  have good : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ wall s (w t) := by
    rcases hb.2.eq_or_lt with he|he
    · exact boundary_rise hs hb he.symm da ha
    · have hd := (wall_cont s).continuousAt.comp da.continuousAt
      have he' : 0 < wall s (w 0) := ha ▸ he
      have hf : ∀ᶠ t in 𝓝 (0:ℝ), 0 < wall s (w t) := hd.eventually (lt_mem_nhds he')
      exact (hf.mono (fun _ h₁ => h₁.le)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,hh,hg⟩ := (rise.and good).exists
  rw [ha] at hh
  exact ⟨w t,hr (mem_range_self _),⟨hb.1.trans hh.le,hg⟩,hh⟩

/-- Applies to all periodic orbits, with no isolation or stability hypothesis. -/
theorem confined {Γ : Set Plane} (h : PeriodicOrbit v Γ) (hp : P ∈ Γ) :
    P.2 ≠ 0 ∧ rad (xy P) < 3 := by
  obtain ⟨s,hs,hx⟩ : ∃ s:ℝ, s^2=1 ∧ 0 ≤ s*P.1 := by
    rcases le_total 0 P.1 with p|p
    · exact ⟨1,by norm_num,by simpa using p⟩
    · exact ⟨-1,by norm_num,by simpa using p⟩
  have hu : wall s P < 0 := lt_of_not_ge (fun hb => Set.disjoint_left.mp (avoids h hs) hp ⟨hx,hb⟩)
  have hr : R P.1 P.2 < 3*P.2^2 := by
    by_contra! hn
    have b : P.2^2 ≤ R P.1 P.2-2*P.2^2 := by linarith only [hn]
    have a : 1 ≤ 1+s*P.1 := by linarith only [hx]
    have t := mul_le_mul a b (sq_nonneg P.2) (le_trans zero_le_one a)
    unfold wall at hu
    linarith only [t,hu]
  have hz : P.2 ≠ 0 := by
    intro he
    rw [he] at hr
    linarith only [hr,radius_nn (x:=P.1) (z:=0)]
  rw [Rsq hz,mul_comm 3] at hr
  exact ⟨hz,lt_of_mul_lt_mul_left hr (sq_nonneg _)⟩

end
end Quartic77.Upper
