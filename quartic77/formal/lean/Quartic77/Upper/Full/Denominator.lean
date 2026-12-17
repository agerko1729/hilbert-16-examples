import Quartic77.Upper.Full.Score
import Quartic77.Upper.Full.Centring

namespace Full77.Upper
open CertReal Quartic77.Fixed
noncomputable section
set_option autoImplicit false
variable {j t w : ℝ} {P : Box} {k : Label}

theorem H_eq (w : ℝ) : H w=w/10^32 := by unfold H a;ring

lemma pole_lower (hw : 0 ≤ w) (hρ : 1/10^17 ≤ k.ρ w) (hβ : (k.β w)^2 ≤ w/10^35) :
    (w+t^2)/10^35 ≤ k.left t w := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hρ 2) hw
  unfold Label.left Coeff.D1 Coeff.sq
  nlinarith only [h₁,hβ,hw,sq_nonneg t,sq_nonneg (t-2*k.β w)]

lemma other_lower (hw : 0 ≤ w) (hβ : |k.β w| ≤ 1/2) (ht : t∈span) :
    1/4 ≤ k.right t w := by
  have hu := ArcSize.prod hβ (abs_le.mpr ht)
  have he : 1/2 ≤ 1+k.β w*t := by linarith only [(abs_le.mp hu).1]
  unfold Label.right Coeff.D2 Coeff.sq
  nlinarith only [he, mul_nonneg (mul_nonneg hw (sq_nonneg (k.ρ w))) (sq_nonneg t)]

lemma den_lower (ht : P.t j∈span) (hw : Interior k w)
    (hr : 1/10^17 ≤ k.ρ w) (hs : |k.β w| ≤ 1/2) (hb : (k.β w)^2 ≤ w/10^35) :
    (w+(P.t j)^2)^2/10^73 ≤ scoreDen P k j w := by
  let t := P.t j
  let v := trueLam P j w
  have ha : SafeAt t v := true_safe ht hw.1.2
  have hu : 0 ≤ w+t^2 := add_nonneg hw.2.1.le (sq_nonneg t)
  have hq : 9/10 ≤ coeff.Q t v := by rw [Q_eq];exact ha.Qlo
  have hk : 5/100 ≤ coeff.K t v := by rw [K_eq];exact ha.Klo
  have hD : (w+t^2)/10^34 ≤ coeff.D t v := by
    change _ ≤ coeff.D t (rat.lam t (H w))
    rw [D_true]
    refine le_trans ?_ (wall_lower (t:=t) ht hw.1.2 hw.1.1)
    rw [H_eq]
    linarith only [sq_nonneg t]
  have hp := pole_lower (t:=t) hw.2.1.le hr hb
  have hz := other_lower hw.2.1.le hs (show t∈span from ht)
  have hK := mul_le_mul hk hk (by norm_num) (by linarith only [hk])
  have hQ := mul_le_mul hq hK (by norm_num) (by linarith only [hq])
  have hc := mul_le_mul hQ hz (by norm_num) (by linarith only [hQ])
  have hd := mul_le_mul hD hp (by positivity) (by linarith only [hD,hu])
  have he := mul_le_mul hc hd (by positivity) (by linarith only [hc])
  change (w+t^2)^2/10^73 ≤ coeff.Q t v*(coeff.K t v*coeff.K t v)*coeff.D t v*k.left t w*k.right t w
  nlinarith only [he,sq_nonneg (w+t^2)]

theorem wide_lower (ht : P.t j∈span) (hw : w∈wide) (hp : 0 < w) :
    (w+(P.t j)^2)^2/10^73 ≤ scoreDen P shifted j w := by
  have h := shifted_size hw
  refine den_lower ht (interior hw hp) (rho_bounds hw).1 (by linarith only [h,hw.2]) ?_
  have hu := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hu
  nlinarith only [hu, mul_le_mul_of_nonneg_left hw.2 hw.1,hw.1]

theorem wide_far (hp : Tab.tree.Has P) (hn : P≠mid) (hj : j∈span) : 1/10 ≤ |P.t j| := by
  have hu := ((checked (w:=0) (by norm_num [wide])).panel P hp).order
  have h₁ : P.lo ≤ P.t j := by
    rw [←P.t_left]
    unfold Box.t
    linarith only [mul_le_mul_of_nonneg_left hj.1 hu.i_mem.1]
  have h₂ : P.t j ≤ P.hi := by
    rw [←P.t_right]
    unfold Box.t
    linarith only [mul_le_mul_of_nonneg_left hj.2 hu.i_mem.1]
  have he : P.hi ≤ -1/10 ∨ 1/10 ≤ P.lo := by
    change P=Tab0.box.real ∨ P=Tab1.box.real ∨ P=Tab2.box.real ∨ P=Tab3.box.real ∨
      P=Tab4.box.real ∨ P=Tab5.box.real at hp
    rcases hp with h|h|h|h|h|h <;> subst P
    · left; norm_num [Table.Box.real,Tab0.box,Tab0.hi]
    · left; norm_num [Table.Box.real,Tab1.box,Tab1.hi]
    · left; norm_num [Table.Box.real,Tab2.box,Tab2.hi]
    · exact (hn rfl).elim
    · right; norm_num [Table.Box.real,Tab4.box,Tab4.lo]
    · right; norm_num [Table.Box.real,Tab5.box,Tab5.lo]
  rcases he with he|he
  · linarith only [he,h₂,neg_le_abs (P.t j)]
  · exact he.trans (h₁.trans (le_abs_self _))

end
end Full77.Upper
