import Quartic77.Upper.Endpoint
import Quartic77.Upper.LogVariation

/-! The derivative majorant near the two contacts and on the irregular arc. -/
namespace Quartic77.Upper
open Fixed
open Cap77 (eps sigma eps_pos sigma_pos sigma_le)
open Cap77.Geom (plus minus prod sq n2)
noncomputable section
set_option autoImplicit false
local notation "d" => (Data.d:ℝ)
local notation "p" => (Data.p:ℝ)
local notation "q" => (Data.q:ℝ)
local notation "ν" => (Data.nu:ℝ)
variable {x y u w i j a b : ℝ}
local infixl:65 " ⊕ᵦ " => plus
local infixl:65 " ⊖ᵦ " => minus
local infixl:70 " ⊗ᵦ " => prod

namespace Clear
def C (x y : ℝ) := W y*z x y^2787
theorem Cp (x y : ℝ) : 0 ≤ C x y := mul_nonneg (Wpos y).le (pow_nonneg (znn x y) _)

theorem Low.cost (hl : Low x y) (h : Disk x y) (hn : L y ≠ 0) :
    C x y*|K x y| ≤ band*cut := by
  have eq : band*cut = dec (9+30300) := by
    rw [dec_add,show dec 9 = band by norm_num [dec,band]]
    rfl
  rcases le_total (dec 14) (z x y) with hh|hh
  · have ha : dec (14*2) ≤ (z x y)^2 := by
      rw [dec_mul]; exact pow_le_pow_left₀ (dec_pos _).le hh _
    have hs := mul_le_mul_of_nonneg_right ha (mul_nonneg (Cp x y) (abs_nonneg (K x y)))
    have he : (z x y)^2*(C x y*|K x y|) = mass x y := by
      unfold C mass
      rw [show z x y^2789 = z x y^2*z x y^2787 from pow_add _ 2 2787]
      ring
    rw [he] at hs
    apply le_of_mul_le_mul_left _ (dec_pos (14*2))
    rw [eq,←dec_add]
    exact (hs.trans hl).trans (dec_le (by decide))
  · have ha : z x y^2787 ≤ dec (14*2787) := by
      rw [dec_mul];exact pow_le_pow_left₀ (znn _ _) hh _
    have hb := mul_le_mul (h.Wsmall hn) ha (pow_nonneg (znn _ _) _) (by norm_num)
    have hk : |K x y| ≤ 60 := h.rot.Kb
    have ht := mul_le_mul hb hk (abs_nonneg _) (show 0 ≤ 3*dec (14*2787) from mul_nonneg (by norm_num) (dec_pos _).le)
    rw [eq]; unfold C
    have he : 10^3*dec (14*2787) ≤ dec (9+30300) := small (by decide)
    linarith only [ht,he,dec_pos (14*2787)]

theorem root_b (l : Bool) : |root l| ≤ 2 := by
  cases l <;> rw [abs_le] <;> constructor <;> linarith only [r₀.1,r₀.2,r₁.1,r₁.2]

theorem Low.anchor (hl : Low x y) (h : Disk x y) (hn : L y ≠ 0)
    (he : |L y| ≤ cut ∨ band ≤ |K x y|) :
    ∃ b : Bool, C x y*|x-root b| ≤ 200*cut ∧ C x y*|L y| ≤ 200*cut := by
  have hc := hl.cost h hn
  have h₁ : C x y ≤ 3 := h.Wz hn _
  have h₂ := Cp x y
  rcases he with he|he
  · obtain ⟨b,hb⟩ := contact h
    have ha := mul_le_mul_of_nonneg_left hb h₂
    have hu := mul_le_mul h₁ he (abs_nonneg _) (by norm_num)
    unfold band at hc
    exact ⟨b,by linarith only [hc,ha,hu,cut_pos],by linarith only [hu,cut_pos]⟩
  · have hh : C x y ≤ cut := by
      have hv := mul_le_mul_of_nonneg_left he h₂
      unfold band at hv hc
      linarith only [hv,hc]
    have a := mul_le_mul hh (h.left ⊖ᵦ root_b false) (abs_nonneg _) cut_pos.le
    have b := mul_le_mul hh h.Lsmall (abs_nonneg _) cut_pos.le
    exact ⟨false,by linarith only [a,cut_pos],by linarith only [b,cut_pos]⟩

theorem den_upper {v : ℝ} (hc : v ≤ 3) (hr : v*|x-a| ≤ 200*cut) :
    v ≤ 300*cut*dens a x := by
  have h : 0 < cut+|x-a| := add_pos_of_pos_of_nonneg cut_pos (abs_nonneg _)
  have hp : v ≤ 300*cut/(cut+|x-a|) := by
    rw [le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_right hc cut_pos.le,hr,cut_pos]
  rw [div_eq_mul_one_div] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left (dens_ge _ _) (mul_nonneg (by norm_num) cut_pos.le))

theorem rest_upper (hl : Low x y) (h : Disk x y) (hn : L y ≠ 0)
    (he : |L y| ≤ cut ∨ band ≤ |K x y|) (a b : ℝ) :
    |err x y a b| ≤ 3000000*cut*
      (dens (root false) x * |a|+dens (root true) x * |a|+dens (-d) y * |b|) := by
  obtain ⟨k,hk,hv⟩ := hl.anchor h hn he
  have hc : C x y ≤ 3 := h.Wz hn _
  have hx : C x y ≤ 300*cut*(dens (root false) x+dens (root true) x) := by
    refine (den_upper hc hk).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) cut_pos.le))
    cases k <;> linarith only [dp (root true) x,dp (root false) x]
  have hy : C x y ≤ 300*cut*dens (-d) y := den_upper hc (by rwa [sub_neg_eq_add])
  have hval : |err x y a b| ≤ C x y * 10000 * (|a|+|b|) := h.errb _ _
  linarith only [hval,mul_le_mul_of_nonneg_right hx (abs_nonneg a),mul_le_mul_of_nonneg_right hy (abs_nonneg b)]
end Clear

end
end Quartic77.Upper
