import Quartic77.Upper.Exterior.PackedPoly

/-!
# Integer evaluation of expressions in approximate polynomials

Each expression carries the radix evaluation, absolute coefficient
sum bound, bidegree, binary scale and rounding error. The polynomials
themselves only occur in the fit theorem.
-/
namespace Quartic77.Packed
set_option autoImplicit false

structure Grid where
  bits : ℕ
  width : ℕ

structure Code (_g : Grid) where
  packed : ℤ
  bound : ℤ
  height : ℕ
  width : ℕ
  prec : ℕ
  err : ℤ

def Grid.u (g : Grid) : ℤ := (radix g.bits:ℤ)^g.width
def Grid.v (g : Grid) : ℤ := radix g.bits

def exactP (g : Grid) (n : ℕ) (p : Poly) : Code g :=
  ⟨pack p g.u g.v,mass p,p.length-1,width p,n,0⟩
def constant (g : Grid) (n : ℕ) (c e : ℤ) : Code g := ⟨c,|c|,0,0,n,e⟩
def unit (g : Grid) (c : ℤ) := constant g 0 c 0

variable {g : Grid} {u v x y : ℝ} {a b : Code g}

def Fits (u v : ℝ) (a : Code g) (x : ℝ) : Prop :=
  ∃ p : Poly, pack p g.u g.v = a.packed ∧ mass p ≤ a.bound ∧
    p.length ≤ a.height+1 ∧ width p ≤ a.width ∧ |2^a.prec*x-eval p u v| ≤ a.err

namespace Code

def factor (a : Code g) (c : ℤ) : Code g :=
  ⟨c*a.packed,|c| *a.bound,a.height,a.width,a.prec,|c| *a.err⟩

def raise (a : Code g) (k : ℕ) : Code g :=
  { a.factor (2^k) with prec := a.prec+k }

def merge (a b : Code g) : Code g :=
  ⟨a.packed+b.packed,a.bound+b.bound,max a.height b.height,max a.width b.width,
    a.prec,a.err+b.err⟩

instance : Add (Code g) := ⟨fun a b =>
  merge (a.raise (b.prec-a.prec)) (b.raise (a.prec-b.prec))⟩
instance : Neg (Code g) := ⟨fun a => a.factor (-1)⟩
instance : Sub (Code g) := ⟨fun a b => a + -b⟩
instance : Mul (Code g) := ⟨fun a b =>
  ⟨a.packed*b.packed,a.bound*b.bound,a.height+b.height,a.width+b.width,
    a.prec+b.prec,a.err*(b.bound+b.err)+b.err*a.bound⟩⟩

end Code

theorem Fits.exactP (g : Grid) (n : ℕ) (p : Poly) (u v : ℝ) :
    Fits u v (exactP g n p) (val n p u v) := by
  refine ⟨p,rfl,le_rfl,by dsimp [Packed.exactP]; omega,le_rfl,?_⟩
  simp only [Packed.exactP,val,Int.cast_zero]
  rw [mul_div_cancel₀ _ (by positivity),sub_self,abs_zero]

theorem Fits.constant {n : ℕ} {c e : ℤ} (h : |2^n*x-c| ≤ e) :
    Fits u v (constant g n c e) x := by
  refine ⟨[[c]],?_,?_,by simp [Packed.constant],by simp [width,Packed.constant],?_⟩
  · simp [pack,MidChord.Poly.atZ,Packed.constant]
  · simp [mass,MidChord.Poly.wt,Packed.constant]
  · simpa [eval,MidChord.Poly.ev,Packed.constant] using h

theorem Fits.unit (g : Grid) (c : ℤ) (u v : ℝ) : Fits u v (unit g c) c :=
  Fits.constant (by simp)

theorem Fits.size (hx : Fits u v a x) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |2^a.prec*x| ≤ (a.bound:ℝ)+a.err := by
  obtain ⟨p,_,hw,_,_,he⟩ := hx
  have hl := (bounded p hu hv).trans (Int.cast_le.mpr hw)
  calc
    _ = |eval p u v+(2^a.prec*x-eval p u v)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hl he)

theorem Fits.factor (hx : Fits u v a x) (c : ℤ) : Fits u v (a.factor c) (c*x) := by
  obtain ⟨p,hp,hw,hh,hd,he⟩ := hx
  refine ⟨times [[c]] p,?_,?_,?_,?_,?_⟩
  · rw [pack_times,hp]; simp [pack,MidChord.Poly.atZ,Code.factor]
  · refine (mass_times _ _).trans ?_
    simpa [mass,MidChord.Poly.wt,Code.factor] using mul_le_mul_of_nonneg_left hw (abs_nonneg c)
  · have := len_times [[c]] p
    change (times [[c]] p).length ≤ 1+(p.length-1) at this
    change (times [[c]] p).length ≤ a.height+1
    omega
  · refine (width_times _ _).trans ?_
    simpa [width,Code.factor] using hd
  · rw [eval_times]
    simp only [eval,MidChord.Poly.ev,mul_zero,add_zero,Code.factor,Int.cast_mul,Int.cast_abs]
    rw [show 2^a.prec*((c:ℝ)*x)-c*eval p u v = c*(2^a.prec*x-eval p u v) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem Fits.neg (hx : Fits u v a x) : Fits u v (-a) (-x) := by
  change Fits u v (a.factor (-1)) (-x)
  simpa using hx.factor (-1)

theorem Fits.raise (hx : Fits u v a x) (k : ℕ) : Fits u v (a.raise k) x := by
  obtain ⟨p,hp,hw,hh,hd,he⟩ := hx.factor (2^k)
  refine ⟨p,hp,hw,hh,hd,?_⟩
  change |(2:ℝ)^(a.prec+k)*x-eval p u v| ≤ (a.factor (2^k)).err
  change |(2:ℝ)^a.prec*((↑((2:ℤ)^k):ℝ)*x)-eval p u v| ≤ (a.factor (2^k)).err at he
  simpa only [Int.cast_pow,Int.cast_ofNat,pow_add,mul_assoc] using he

private theorem Fits.merge (hx : Fits u v a x) (hy : Fits u v b y)
    (heq : a.prec = b.prec) : Fits u v (a.merge b) (x+y) := by
  obtain ⟨p,hp,hw,hh,hd,he⟩ := hx
  obtain ⟨q,jp,jw,jh,jd,je⟩ := hy
  refine ⟨plus p q,?_,(mass_plus _ _).trans (add_le_add hw jw),?_,
    (width_plus _ _).trans (max_le_max hd jd),?_⟩
  · rw [pack_plus,hp,jp]; rfl
  · have := len_plus p q
    change (plus p q).length ≤ max a.height b.height+1
    omega
  · change |(2:ℝ)^a.prec*(x+y)-eval _ u v| ≤ ((a.err+b.err:ℤ):ℝ)
    rw [eval_plus,Int.cast_add,←heq] at *
    rw [show (2:ℝ)^a.prec*(x+y)-(eval p u v+eval q u v) =
      (2^a.prec*x-eval p u v)+(2^a.prec*y-eval q u v) by ring]
    exact (abs_add_le _ _).trans (add_le_add he je)

theorem Fits.add (hx : Fits u v a x) (hy : Fits u v b y) : Fits u v (a+b) (x+y) :=
  (hx.raise (b.prec-a.prec)).merge (hy.raise (a.prec-b.prec))
    (by change a.prec+(b.prec-a.prec)=b.prec+(a.prec-b.prec); omega)

theorem Fits.sub (hx : Fits u v a x) (hy : Fits u v b y) : Fits u v (a-b) (x-y) :=
  hx.add hy.neg

theorem Fits.mul (hx : Fits u v a x) (hy : Fits u v b y) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (a*b) (x*y) := by
  have hy' := hy.size hu hv
  obtain ⟨p,hp,hw,hh,hd,he⟩ := hx
  obtain ⟨q,jp,jw,jh,jd,je⟩ := hy
  refine ⟨times p q,?_,?_,?_,(width_times _ _).trans (add_le_add hd jd),?_⟩
  · rw [pack_times,hp,jp]; rfl
  · exact (mass_times _ _).trans (mul_le_mul hw jw (mass_nn q) ((mass_nn p).trans hw))
  · have := len_times p q
    change (times p q).length ≤ a.height+b.height+1
    omega
  · have hp' := (bounded p hu hv).trans (Int.cast_le.mpr hw)
    change |(2:ℝ)^(a.prec+b.prec)*(x*y)-eval _ u v| ≤
      ((a.err*(b.bound+b.err)+b.err*a.bound:ℤ):ℝ)
    rw [eval_times,pow_add]
    push_cast
    rw [show (2:ℝ)^a.prec*2^b.prec*(x*y)-eval p u v*eval q u v =
      (2^a.prec*x-eval p u v)*(2^b.prec*y)+(2^b.prec*y-eval q u v)*eval p u v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul _ (eval p u v)]
    exact add_le_add (mul_le_mul he hy' (abs_nonneg _) ((abs_nonneg _).trans he))
      (mul_le_mul je hp' (abs_nonneg _) ((abs_nonneg _).trans je))

end Quartic77.Packed
