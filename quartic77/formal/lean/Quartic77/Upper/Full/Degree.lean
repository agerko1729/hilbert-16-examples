import Quartic77.Upper.Full.Jet
import Quartic77.Upper.Full.Normal
import Quartic77.Full.FOLevel

/-! Formal degree bounds for bivariate proposals restricted to parabolas. -/
namespace Full77.Upper
open CertReal
noncomputable section
set_option autoImplicit false

def Poly (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ x, p.eval x = f x

namespace Poly
open Polynomial
variable {m n : ℕ} {f g : ℝ → ℝ}

theorem mono (h : Poly n f) (he : n ≤ m) : Poly m f := by
  obtain ⟨p,hp,heq⟩ := h
  exact ⟨p,hp.trans he,heq⟩
theorem const (c : ℝ) : Poly 0 (fun _ => c) := ⟨C c,by simp,by simp⟩
theorem var : Poly 1 (fun x => x) := ⟨X,by simp,by simp⟩
theorem add (hf : Poly m f) (hg : Poly n g) : Poly (max m n) (fun x => f x+g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le_max hp hq),fun x => by rw [eval_add,he,he']⟩
theorem sub (hf : Poly m f) (hg : Poly n g) : Poly (max m n) (fun x => f x-g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le_max hp hq),fun x => by rw [eval_sub,he,he']⟩
theorem mul (hf : Poly m f) (hg : Poly n g) : Poly (m+n) (fun x => f x*g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun x => by rw [eval_mul,he,he']⟩

theorem linear (c : ℝ) : Poly 1 (fun x => c*x) := (const c).mul var
theorem quadratic (c : ℝ) : Poly 2 (fun x => c*x^2) := by
  simpa only [pow_two] using (const c).mul (var.mul var)

theorem line (p : MidChord.Poly.P) (a : ℝ) :
    Poly p.length (fun x => MidChord.Poly.ev p (a*x)) := by
  induction p with
  | nil => exact const 0
  | cons c p ih => exact ((const (c:ℝ)).add ((linear a).mul ih)).mono (by simp;omega)

def order : Level.Rows → ℕ
  | [] => 0
  | c::p => max c.length (2+order p)

theorem rows (p : Level.Rows) (a b : ℝ) :
    Poly (order p) (fun x => Level.eval p (a*x) (b*x^2)) := by
  induction p with
  | nil => exact const 0
  | cons c p ih => exact (line c a).add ((quadratic b).mul ih)

theorem val (p : Level.Rows) (a b : ℝ) (h : order p ≤ n) :
    Poly n (fun x => Level.val p (a*x) (b*x^2)) := by
  have he := (rows p a b).mul (const (Level.S:ℝ)⁻¹)
  simpa only [Level.val,div_eq_mul_inv] using he.mono h

theorem variation {B : ℝ} (h : Poly n f) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ B)
    (hz : f 0=0) {x : ℝ} (hx : |x| ≤ 1) : |f x| ≤ 2*(n:ℝ)^2*B*|x| := by
  obtain ⟨p,hp,he⟩ := h
  have hr := Quartic77.PolyBound.variation hp (fun y hy => by rw [he];exact hb y hy) hx
    (show |(0:ℝ)| ≤ 1 by norm_num)
  simpa only [he,hz,sub_zero] using hr

theorem jet {B C : ℝ} (h : Poly n f) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ B)
    (hc : ∀ x, |x| ≤ 1 → |f x| ≤ C*|x|^3) {x : ℝ} (hx : |x| ≤ 1) :
    |f x| ≤ (2*(n:ℝ)^2)^3*B*|x|^3 := by
  obtain ⟨p,hp,he⟩ := h
  simp_rw [← he] at hb hc ⊢
  exact Quartic77.PolyBound.jet hp hb hc x hx

end Poly

structure Degree where
  fn : ℝ → ℝ
  cost : ℕ
  proof : Poly cost fn

namespace Degree
def of {f : ℝ → ℝ} {n : ℕ} (h : Poly n f) : Degree := ⟨f,n,h⟩
def const (x : ℝ) : Degree := of (Poly.const x)
instance : OfNat Degree 0 := ⟨const 0⟩
instance : OfNat Degree 1 := ⟨const 1⟩
instance : OfNat Degree 2 := ⟨const 2⟩
instance : OfNat Degree 5 := ⟨const 5⟩
instance : Add Degree := ⟨fun f g => of (f.proof.add g.proof)⟩
instance : Sub Degree := ⟨fun f g => of (f.proof.sub g.proof)⟩
instance : Mul Degree := ⟨fun f g => of (f.proof.mul g.proof)⟩
def fields : Coeff Degree where
  m := const coeff.m
  nu := const coeff.nu
  scale := const coeff.scale
  p := const coeff.p
  q := const coeff.q
  c := const coeff.c
  e := const coeff.e
  d := const coeff.d
  U0 := const coeff.U0
  W0 := const coeff.W0
  gamma := const coeff.gamma
  g := const coeff.g
  a0 := const coeff.a0
  a1 := const coeff.a1
  a2 := const coeff.a2
  a3 := const coeff.a3
  a4 := const coeff.a4
  a5 := const coeff.a5
  t0 := const coeff.t0
  t1 := const coeff.t1
  t3 := const coeff.t3
  t5 := const coeff.t5
  uU := const coeff.uU
  uW := const coeff.uW
  r0 := const coeff.r0
  r1 := const coeff.r1
  r2 := const coeff.r2
  s0 := const coeff.s0
  s1 := const coeff.s1
  s2 := const coeff.s2

theorem result {n : ℕ} (D : Degree) (h : D.cost ≤ n) : Poly n D.fn := D.proof.mono h
end Degree

end
end Full77.Upper
