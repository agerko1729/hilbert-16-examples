import Quartic77.Upper.Exterior.SlopeFlow

/-!
# Locating the right wall contact

An absolute error in the equation K(x)+k(Q(x))=0 controls the
contact position even when k is too small to resolve directly.
The proof uses a local derivative bound and uniqueness of contacts.
-/
namespace Lower77.Flow
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
noncomputable section
set_option autoImplicit false
variable {F x y ε : ℝ}
local notation "m" => Chart.m
abbrev strip := Icc (-125/1000:ℝ) (-123/1000)
abbrev interior := Icc (-12455/100000:ℝ) (-1231/10000)
def power (F x : ℝ) := kAt F (Q x)
def G (F x : ℝ) := K x+power F x
def speed (x : ℝ) := m*Q' x / Q x

theorem strip_pos (hx : x ∈ strip) : 9/10 < Q x := by
  rw [Low77.Q_eq]
  change 9/10 < 1-d^2-x^2
  nlinarith only [hx.1,hx.2,Peak77.d_sharp.1,Peak77.d_sharp.2]

theorem strip_speed (hx : x ∈ strip) : 0 ≤ speed x ∧ speed x ≤ 780 := by
  have hp := strip_pos hx
  have hu : 0 < Q x := by linarith
  unfold speed Q'
  rw [Chart.m_eq]
  constructor
  · apply div_nonneg _ hu.le
    linarith only [hx.2]
  · apply (div_le_iff₀ hu).mpr
    linarith only [hx.1,hp]

theorem strip_der (hx : x ∈ strip) : 23/10 ≤ K' x ∧ K' x ≤ 232/100 := by
  unfold K'
  have hl := mul_le_mul_of_nonneg_left hx.1 Contact.a_pos.le
  have hr := mul_le_mul_of_nonneg_left hx.2 Contact.a_pos.le
  constructor <;> linarith only [hl,hr,Low77.a_range.1,Low77.a_range.2,
    Low77.b_range.1,Low77.b_range.2]

theorem in_strip (hx : x ∈ interior) (hy : |y-x| ≤ 1/10^7) : y ∈ strip := by
  rw [abs_le] at hy
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem K_close (hx : x ∈ interior) : -271/100000 ≤ K x := by
  let u := Low77.epX false
  have hp : K u = 0 := by rw [Low77.K_split]; simp [u]
  have hs := in_strip hx (by simp : |x-x| ≤ (1:ℝ)/10^7)
  have hu : u ∈ strip := by
    constructor <;> linarith only [Low77.ep_left.1,Low77.ep_left.2]
  rcases le_total x u with he|he
  · have hd := slope he (fun t _ => (Late77.Wall.kd t).differentiableAt)
      (ε:=232/100) (fun t ht => by
        rw [(Late77.Wall.kd _).deriv]
        have hh := strip_der ⟨hs.1.trans ht.1.le,ht.2.le.trans hu.2⟩
        exact abs_le.mpr ⟨by linarith only [hh.1],hh.2⟩)
    rw [hp] at hd
    linarith only [hx.1,Low77.ep_left.2,(abs_le.mp hd).2]
  · have hk : 0 ≤ K x := by
      rw [Low77.K_split]
      exact mul_nonneg (mul_nonneg Contact.a_pos.le (sub_nonneg.mpr he))
        (by linarith only [Low77.ep_right.1,hx.2])
    linarith

theorem power_pos (F x : ℝ) : 0 < power F x := Peak77.Nominal.kAt_pos _ _

theorem power_der (F : ℝ) (hx : x ∈ strip) : HasDerivAt (power F) (-speed x*power F x) x := by
  have hp := strip_pos hx
  apply ((k_der F (by linarith : 0 < Q x)).comp x (Late77.Wall.qd x)).congr_deriv
  unfold speed power
  ring

theorem power_anti (F : ℝ) (hx : x ∈ strip) (hy : y ∈ strip) (h : x ≤ y) :
    power F y ≤ power F x := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact k_anti F (lt_trans (by norm_num) (strip_pos hx))
      (q_order (by linarith only [hy.2]) h).le

private theorem power_close (hx : x ∈ interior) (hg : |G F x| ≤ 1/10^8)
    (hy : |y-x| ≤ 1/10^7) : power F y ≤ 275/100000 := by
  have hs := in_strip hx (by simp : |x-x| ≤ (1:ℝ)/10^7)
  have hu := in_strip hx hy
  have hl : power F x ≤ 272/100000 := by
    unfold G at hg
    linarith only [K_close hx,(abs_le.mp hg).2]
  rcases le_total x y with he|he
  · linarith only [power_anti F hs hu he,hl]
  · have hc : Icc y x ⊆ strip := Icc_subset_Icc hu.1 hs.2
    have hd := slope he (fun t ht => (power_der F (hc ht)).differentiableAt)
      (ε:=780*power F y) (fun t ht => by
        have hv := hc (Ioo_subset_Icc_self ht)
        rw [(power_der F hv).deriv,abs_mul,abs_neg,abs_of_nonneg (strip_speed hv).1,abs_of_pos (power_pos _ _)]
        exact mul_le_mul (strip_speed hv).2 (power_anti F hu hv ht.1.le) (power_pos _ _).le (by norm_num))
    have hb := mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (power_pos F y).le
    linarith only [hl,hb,(abs_le.mp hd).1]

theorem rise (hx : x ∈ interior) (hg : |G F x| ≤ 1/10^8) (hy : |y-x| ≤ 1/10^7) :
    DifferentiableAt ℝ (G F) y ∧ 1/10 ≤ deriv (G F) y := by
  have hu := in_strip hx hy
  have hd : HasDerivAt (G F) (K' y+-speed y*power F y) y := (Late77.Wall.kd y).add (power_der F hu)
  have hl := mul_le_mul (strip_speed hu).2 (power_close hx hg hy) (power_pos _ _).le (by norm_num)
  rw [hd.deriv]
  exact ⟨hd.differentiableAt,by linarith only [hl,(strip_der hu).1]⟩

private theorem growth {G : ℝ → ℝ} (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, DifferentiableAt ℝ G z ∧ 1/10 ≤ deriv G z) :
    (y-x)/10 ≤ G y-G x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope G h
    (fun _ hu => (hd _ hu).1.continuousAt.continuousWithinAt)
    (fun _ hu => (hd _ (Ioo_subset_Icc_self hu)).1.differentiableWithinAt)
  have hv := (hd _ (Ioo_subset_Icc_self hs)).2
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at hv
  linarith only [hv]

theorem near_zero (hx : x ∈ interior) (hg : |G F x| ≤ ε) (he : ε ≤ 1/10^8) :
    ∃ y ∈ strip, |y-x| ≤ 10*ε ∧ G F y = 0 := by
  have hp := (abs_nonneg _).trans hg
  let a := x-10*ε
  let b := x+10*ε
  have ha : a ≤ x := by dsimp [a]; linarith
  have hb : x ≤ b := by dsimp [b]; linarith
  have hf {z : ℝ} (hz : z ∈ Icc a b) : |z-x| ≤ 10*ε := by
    dsimp [a,b] at hz; exact abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  have hd {z : ℝ} (hz : z ∈ Icc a b) := rise hx (hg.trans he) ((hf hz).trans (by linarith))
  have hc : ContinuousOn (G F) (Icc a b) := fun _ hz => (hd hz).1.continuousAt.continuousWithinAt
  have h₁ := growth ha (fun _ hz => hd (Icc_subset_Icc_right hb hz))
  have h₂ := growth hb (fun _ hz => hd (Icc_subset_Icc_left ha hz))
  have hs : 0 ∈ Icc (G F a) (G F b) := by
    have hu : x-a=10*ε := by unfold a; ring
    have hv : b-x=10*ε := by unfold b; ring
    constructor <;> linarith only [h₁,h₂,hu,hv,(abs_le.mp hg).1,(abs_le.mp hg).2]
  obtain ⟨z,hz,h⟩ := intermediate_value_Icc (ha.trans hb) hc hs
  exact ⟨z,in_strip hx ((hf hz).trans (by linarith)),hf hz,h⟩

theorem power_height (he : G F x = 0) : K x < 0 ∧ Contact.height x = F := by
  unfold G at he
  have hn : K x = -power F x := by linarith
  have hp := power_pos F x
  refine ⟨by linarith,?_⟩
  change Real.log (Q x)+Real.log (K x)/m=_
  rw [hn,Real.log_neg_eq_log,power,kAt,Real.log_exp,mul_div_cancel_left₀ _ Chart.m_pos.ne']
  ring

theorem contact_close (ht : Good F) (hl : l F ≤ -1248/10000)
    (hx : x ∈ interior) (hg : |G F x| ≤ ε) (he : ε ≤ 1/10^8) : |r F-x| ≤ 10*ε := by
  obtain ⟨y,hy,hb,hz⟩ := near_zero hx hg he
  have heq := power_height hz
  have hc : Contacts F (l F) y :=
    ⟨by linarith only [hl,hx.1,(abs_le.mp hb).1,he],by linarith only [hy.2],
      ht.contacts.left,⟨by linarith only [strip_pos hy],heq.1⟩,ht.contacts.lo,heq.2⟩
  have hh : r F = y := congrArg Prod.snd hc.eq
  rwa [hh]

end
end Lower77.Flow
