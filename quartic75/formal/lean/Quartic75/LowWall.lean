import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Derivative identities at a cut contact

All functions in this module are restricted to the cut. The variable
is the abscissa, except in `moving_endpoint` where it is the height.
These identities apply to either contact and either sign of the height.
They require the indicated first derivatives, including that of the
primitive F. No integration on an arc is assumed or concluded here.
-/

noncomputable section
namespace Quartic75.Exterior.Wall
open Filter
open scoped Topology

def N (P ν T T' Q Q' : ℝ) : ℝ := (P - ν*T')*Q - (1-ν)*T*Q'

/-- On the cut the form ψ has primitive F + νT/(QK). -/
theorem cut_primitive {Q K F T : ℝ → ℝ} {P ν x Q' K' T' : ℝ}
    (hq : HasDerivAt Q Q' x) (hk : HasDerivAt K K' x) (ht : HasDerivAt T T' x)
    (hf : HasDerivAt F (N P ν (T x) T' (Q x) Q' / (Q x ^ 2 * K x)) x)
    (q0 : Q x ≠ 0) (k0 : K x ≠ 0) :
    HasDerivAt (fun z => F z + ν * T z / (Q z * K z))
      (P / (Q x * K x) - T x / (Q x * K x) * (Q' / Q x + ν * K' / K x)) x := by
  apply (hf.add ((ht.const_mul ν).div (hq.mul hk) (mul_ne_zero q0 k0))).congr_deriv
  dsimp [N]
  field_simp
  ring

def height (m : ℝ) (Q K : ℝ → ℝ) (x : ℝ) : ℝ := Q x ^ m * K x

def rate (m q k q' k' : ℝ) : ℝ := q ^ m * (q * k' + m * k * q') / q

theorem height_deriv {Q K : ℝ → ℝ} {m x Q' K' : ℝ}
    (hq : HasDerivAt Q Q' x) (hk : HasDerivAt K K' x) (q0 : Q x ≠ 0) :
    HasDerivAt (height m Q K) (rate m (Q x) (K x) Q' K') x := by
  apply ((hq.rpow_const (p := m) (.inl q0)).mul hk).congr_deriv
  dsimp [rate]
  rw [Real.rpow_sub_one q0]
  field_simp
  ring

/-- The contact contribution to the low slope cancels the derivative of F. -/
theorem primitive_contact {Q K F c : ℝ → ℝ} {m h n Q' K' c' : ℝ}
    (hc : HasDerivAt c c' h) (hi : height m Q K ∘ c =ᶠ[𝓝 h] id)
    (hq : HasDerivAt Q Q' (c h)) (hk : HasDerivAt K K' (c h))
    (hf : HasDerivAt F (n / (Q (c h) ^ 2 * K (c h))) (c h))
    (q0 : Q (c h) ≠ 0) (k0 : K (c h) ≠ 0) :
    h * deriv (F ∘ c) h =
      n / (Q (c h) * (Q (c h) * K' + m * K (c h) * Q')) := by
  have hr := ((height_deriv (m := m) hq hk q0).comp h hc).unique
    ((hasDerivAt_id h).congr_of_eventuallyEq hi)
  have hu : Q (c h) ^ m * K (c h) = h := hi.eq_of_nhds
  have hp : Q (c h) * K' + m * K (c h) * Q' ≠ 0 := by
    intro he
    simp [rate, he] at hr
  rw [(hf.comp h hc).deriv]
  calc
    _ = (Q (c h) ^ m * K (c h)) * (n / (Q (c h) ^ 2 * K (c h)) * c') := by rw [hu]
    _ = n / (Q (c h) * (Q (c h) * K' + m * K (c h) * Q')) *
        (rate m (Q (c h)) (K (c h)) Q' K' * c') := by
          unfold rate
          generalize Q (c h) * K' + m * K (c h) * Q' = r at hp ⊢
          field_simp
    _ = _ := by rw [hr, mul_one]

def P (q q' k' u u' w w' a b a₂ b₂ G : ℝ) : ℝ :=
  w'*a - u'*b - q * (w*a₂ - u*b₂)*q'/2 - G*k'

def E (m q a a' a₂ : ℝ) : ℝ := (m-1)*a + q*a' + a₂*q^2/2

def Bw (m : ℝ) (Q U W T A B : ℝ → ℝ) (x : ℝ) : ℝ :=
  (W x * A (Q x) - U x * B (Q x) - (1/m) * T x) / Q x

def Hw (m G : ℝ) (Q F : ℝ → ℝ) (x : ℝ) : ℝ := m*G / Q x + F x

/-- The boundary expression with *varying* height h(x). Its derivative
includes the explicit height derivative −H as well as the wall motion. -/
def edge (m G : ℝ) (Q K U W T A B F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Q x ^ m * Bw m Q U W T A B x - height m Q K x * Hw m G Q F x

/-- The signed endpoint term from the ordinary arc, per unit abscissa. -/
def arc (m q q' u w a a' a₂ b b' b₂ : ℝ) : ℝ :=
  q^m / q^2 * (u * E m q b b' b₂ - w * E m q a a' a₂) * q'

theorem edge_deriv {Q K U W T A B F : ℝ → ℝ}
    {m G a₂ b₂ x Q' K' U' W' T' A' B' : ℝ}
    (hq : HasDerivAt Q Q' x) (hk : HasDerivAt K K' x)
    (hu : HasDerivAt U U' x) (hw : HasDerivAt W W' x) (ht : HasDerivAt T T' x)
    (ha : HasDerivAt A A' (Q x)) (hb : HasDerivAt B B' (Q x))
    (hf : HasDerivAt F
      (N (P (Q x) Q' K' (U x) U' (W x) W' (A (Q x)) (B (Q x)) a₂ b₂ G)
        (1/m) (T x) T' (Q x) Q' / (Q x ^ 2 * K x)) x)
    (m0 : m ≠ 0) (q0 : Q x ≠ 0) (k0 : K x ≠ 0) :
    HasDerivAt (edge m G Q K U W T A B F)
      (rate m (Q x) (K x) Q' K' * (G / Q x - Hw m G Q F x)
        - arc m (Q x) Q' (U x) (W x) (A (Q x)) A' a₂ (B (Q x)) B' b₂) x := by
  have hB := (((hw.mul (ha.comp x hq)).sub (hu.mul (hb.comp x hq))).sub
    (ht.const_mul (1/m))).div hq q0
  have hH := ((hasDerivAt_const x (m*G)).div hq q0).add hf
  have hz := (hq.rpow_const (p := m) (.inl q0)).mul hB
  apply (hz.sub ((height_deriv (m := m) hq hk q0).mul hH)).congr_deriv
  dsimp [height, rate, arc, N, P, Hw, E]
  rw [Real.rpow_sub_one q0]
  field_simp
  ring

/-- The edge derivative and the moving arc endpoint sum to Y = G/Q − H.
Here e, H, R and A are the edge function, the height, its rate and
the arc contribution per unit abscissa from `edge_deriv`. -/
theorem moving_endpoint {c e H : ℝ → ℝ} {R A Y c' h : ℝ}
    (hc : HasDerivAt c c' h) (hi : H ∘ c =ᶠ[𝓝 h] id)
    (hr : HasDerivAt H R (c h)) (he : HasDerivAt e (R*Y - A) (c h)) :
    deriv (e ∘ c) h + A * c' = Y := by
  have hu := (hr.comp h hc).unique ((hasDerivAt_id h).congr_of_eventuallyEq hi)
  rw [(he.comp h hc).deriv]
  calc
    _ = (R*c') * Y := by ring
    _ = Y := by rw [hu, one_mul]

end Quartic75.Exterior.Wall

