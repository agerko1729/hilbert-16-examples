import Quartic77.Upper.Exterior.Maxima

/-!
# Strong concavity on either exterior component of the wall

The logarithms of the two distances to the ellipse are concave.
The circle contributes a quadratic gap of at least one times
the squared distance between the points.
-/
namespace Lower77.Wall
open Quartic77.Fixed Quartic77.Fixed.Dyadic Set
open Low77 (epX ep_order)
open PK77 (den)
open Peak77.Nominal (Positive)
noncomputable section
set_option autoImplicit false
variable {F x y s a b : ℝ}
local notation "m" => Chart.m
local notation "xm" => epX false
local notation "xp" => epX true

def ok (s : ℝ) := 0 < Q s ∧ K s < 0
def slope (x : ℝ) := den x / (m * Q x * K x)

theorem pos_mark (hp : 0 < x) (hk : K x < 0) : xp < x := by
  rw [Low77.K_split] at hk
  have he : 0 ≤ x-xm := by linarith only [Low77.ep_left.2,hp]
  exact sub_neg.mp (neg_of_mul_neg_right hk (mul_nonneg Contact.a_pos.le he))

theorem between (hx : ok x) (hy : ok y) (hs : 0 < x*y) (h : s ∈ Icc x y) : ok s := by
  rcases mul_pos_iff.mp hs with ⟨hx',_⟩|⟨_,hy'⟩
  · have he := (pos_mark hx' hx.2).trans_le h.1
    have hu : Q y ≤ Q s := by
      simp only [Low77.Q_eq]; nlinarith only [hx',h.1,h.2]
    refine ⟨hy.1.trans_le hu,?_⟩
    rw [Low77.K_split]
    exact mul_neg_of_pos_of_neg (mul_pos Contact.a_pos (sub_pos.mpr (ep_order.trans he))) (sub_neg.mpr he)
  · have he := h.2.trans_lt (neg_mark hy' hy.2)
    have hu : Q x ≤ Q s := by
      simp only [Low77.Q_eq]; nlinarith only [hy',h.1,h.2]
    refine ⟨hx.1.trans_le hu,?_⟩
    rw [Low77.K_split]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Contact.a_pos (sub_neg.mpr he))
      (sub_pos.mpr (he.trans ep_order))

private theorem log_le (hs : 0 < x*y) : Real.log y - Real.log x ≤ (y-x)/x := by
  have hp : 0 < y/x := div_pos_iff.mpr (mul_pos_iff.mp (mul_comm x y ▸ hs))
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hs.ne'
  rw [←Real.log_div hy hx,sub_div,div_self hx]
  exact Real.log_le_sub_one_of_pos hp

private theorem kd (x : ℝ) : K' x = Contact.a*(xp-x)-Contact.a*(x-xm) := by
  have ht := (((hasDerivAt_id' x).sub_const xm).const_mul Contact.a).mul
    ((hasDerivAt_const x xp).sub (hasDerivAt_id' x))
  have hf : HasDerivAt K (Contact.a*(xp-x)-Contact.a*(x-xm)) x := by
    apply (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall Low77.K_split)).congr_deriv
    change Contact.a*1*(xp-x)+Contact.a*(x-xm)*(0-1)=_
    ring
  exact (Late77.Wall.kd x).unique hf

private theorem logK (hx : ok x) (hy : ok y) (hs : 0 < x*y) :
    Real.log (K y)-Real.log (K x) ≤ (y-x)*K' x/K x := by
  obtain ⟨h₁,h₂⟩ : 0 < (x-xm)*(y-xm) ∧ 0 < (xp-x)*(xp-y) := by
    rcases mul_pos_iff.mp hs with ⟨p,q⟩|⟨p,q⟩
    · have a := pos_mark p hx.2
      have b := pos_mark q hy.2
      exact ⟨mul_pos (sub_pos.mpr (ep_order.trans a)) (sub_pos.mpr (ep_order.trans b)),
        mul_pos_of_neg_of_neg (sub_neg.mpr a) (sub_neg.mpr b)⟩
    · have a := neg_mark p hx.2
      have b := neg_mark q hy.2
      exact ⟨mul_pos_of_neg_of_neg (sub_neg.mpr a) (sub_neg.mpr b),
        mul_pos (sub_pos.mpr (a.trans ep_order)) (sub_pos.mpr (b.trans ep_order))⟩
  obtain ⟨p,q⟩ := mul_ne_zero_iff.mp h₁.ne'
  obtain ⟨r,t⟩ := mul_ne_zero_iff.mp h₂.ne'
  have ha := Contact.a_pos.ne'
  have h : (y-x)*K' x/K x = ((y-xm)-(x-xm))/(x-xm)+((xp-y)-(xp-x))/(xp-x) := by
    rw [Low77.K_split,kd]
    field_simp
    ring
  rw [h,Low77.K_split,Low77.K_split,Real.log_mul (mul_ne_zero ha q) t,Real.log_mul ha q,
    Real.log_mul (mul_ne_zero ha p) r,Real.log_mul ha p]
  linarith only [log_le h₁,log_le h₂]

private theorem logQ (hx : ok x) (hy : ok y) :
    Real.log (Q y)-Real.log (Q x) ≤ (y-x)*Q' x/Q x-(x-y)^2 := by
  have hl := log_le (mul_pos hx.1 hy.1)
  apply hl.trans
  rw [div_le_iff₀ hx.1,sub_mul,div_mul_cancel₀ _ hx.1.ne']
  have hh : Q x ≤ 1 := by rw [Low77.Q_eq];linarith only [sq_nonneg x,sq_nonneg (Data.d:ℝ)]
  have h := mul_le_of_le_one_right (sq_nonneg (x-y)) hh
  have he : Q y-Q x = (y-x)*Q' x - (x-y)^2 := by
    rw [Low77.Q_eq,Low77.Q_eq];unfold Q'; ring
  linarith only [he,h]

theorem tangent (hx : ok x) (hy : ok y) (hs : 0 < x*y) :
    Contact.height y ≤ Contact.height x+(y-x)*slope x-(x-y)^2 := by
  have hk := div_le_div_of_nonneg_right (logK hx hy hs) Chart.m_pos.le
  have he : (y-x)*slope x = (y-x)*Q' x/Q x + (y-x)*K' x/K x/m := by
    change (y-x)*((Q x*K' x+m*K x*Q' x)/(m*Q x*K x))=_
    field_simp [Chart.m_pos.ne',hx.1.ne',hx.2.ne]
    ring
  change Real.log (Q y)+Real.log (K y)/m ≤ Real.log (Q x)+Real.log (K x)/m + _ - _
  rw [sub_div] at hk
  linarith only [he,hk,logQ hx hy]

theorem interpolant (hx : ok x) (hy : ok y) (hs : 0 < x*y)
    (hl : F ≤ Contact.height x) (hr : F ≤ Contact.height y) (h : s ∈ Icc x y) :
    F+(s-x)*(y-s) ≤ Contact.height s := by
  rcases (h.1.trans h.2).eq_or_lt with rfl|ho
  · have he := le_antisymm h.2 h.1
    simpa [he] using hl
  have hm := between hx hy hs h
  obtain ⟨p,q⟩ : 0 < s*x ∧ 0 < s*y := by
    rcases mul_pos_iff.mp hs with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨mul_pos (a.trans_le h.1) a,mul_pos (a.trans_le h.1) b⟩
    · exact ⟨mul_pos_of_neg_of_neg (h.2.trans_lt b) a,mul_pos_of_neg_of_neg (h.2.trans_lt b) b⟩
  have hp := mul_le_mul_of_nonneg_left (hl.trans (tangent hm hx p)) (sub_nonneg.mpr h.2)
  have hq := mul_le_mul_of_nonneg_left (hr.trans (tangent hm hy q)) (sub_nonneg.mpr h.1)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ho)
  linarith only [hp,hq]

end
end Lower77.Wall
