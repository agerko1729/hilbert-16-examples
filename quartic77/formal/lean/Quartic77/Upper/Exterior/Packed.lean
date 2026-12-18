import Quartic77.Upper.Exterior.PackedCheck
import Quartic77.Upper.Exterior.PackedModel

/-!
# Uniform residual and range bounds for bivariate approximations

The representation remains exact throughout expression evaluation.
The mask criterion checks the final residual at the original scale.
-/
namespace Quartic77.Packed
set_option autoImplicit false

variable {g : Grid} {x u v : ℝ} {a : Code g} {d n : ℕ} {p : Poly} {l r : ℤ}

def Code.count (a : Code g) := g.width * (a.height+1)
def Code.tol (a : Code g) (d : ℕ) := 2^(a.prec-d-Nat.log2 a.count-2)

def Code.Small (a : Code g) (d : ℕ) : Prop :=
  let t := a.tol d
  a.width < g.width ∧ 2*t ≤ radix g.bits ∧ a.bound+t < (radix g.bits:ℤ) ∧
    (↑(a.count*t:ℕ)+a.err)*2^d ≤ (2:ℤ)^a.prec ∧ Mask g.bits a.count t a.packed
  deriving Decidable

theorem Fits.small (hx : Fits u v a x) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hs : a.Small d) :
    |x| ≤ 1/2^d := by
  obtain ⟨p,hp,hw,hh,hd,he⟩ := hx
  obtain ⟨ha,hb,hc,hf,hm⟩ := hs
  rw [←hp] at hm
  have ht : 0 < a.tol d := by unfold Code.tol; positivity
  have hq : mass p ≤ (↑(a.count*a.tol d:ℕ):ℤ) :=
    decode ht hb p (hd.trans_lt ha) (by omega) hh hm
  have hq' : (mass p:ℝ) ≤ (a.count*a.tol d:ℕ) := by exact_mod_cast hq
  have hf' : ((↑(a.count*a.tol d:ℕ):ℝ)+a.err)*2^d ≤ 2^a.prec := by exact_mod_cast hf
  have hy : 2^a.prec * |x| ≤ (↑(a.count*a.tol d:ℕ):ℝ)+a.err := by
    calc
      _ = |eval p u v+(2^a.prec*x-eval p u v)| := by
        rw [show eval p u v+(2^a.prec*x-eval p u v)=2^a.prec*x by ring,abs_mul,
          abs_of_pos (by positivity : (0:ℝ)<2^a.prec)]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((bounded p hu hv).trans hq') he)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^a.prec)
  rw [←mul_assoc,mul_one]
  exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans hf'

def head (p : Poly) : ℤ := (p.headD []).headD 0
def rest (p : Poly) : ℤ := mass p - (head p).natAbs

theorem variation (p : Poly) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |eval p u v-head p| ≤ rest p := by
  cases p with
  | nil => simp [eval,mass,head,rest]
  | cons c p =>
    have hb : |u*eval p u v| ≤ mass p := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (bounded p hu hv)
    cases c with
    | nil => simpa [eval,mass,head,rest,MidChord.Poly.ev,MidChord.Poly.wt] using hb
    | cons b c =>
      have hc : |v*MidChord.Poly.ev c v| ≤ MidChord.Poly.wt c := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (MidChord.Poly.bound c hv)
      have hd := (abs_add_le _ _).trans (add_le_add hc hb)
      simpa [eval,mass,head,rest,MidChord.Poly.ev,MidChord.Poly.wt,add_assoc] using hd

def Range (n : ℕ) (p : Poly) (l r : ℤ) (d : ℕ) : Prop :=
  0 < d ∧ l*2^n ≤ (head p-rest p)*d ∧ (head p+rest p)*d ≤ r*2^n
  deriving Decidable

theorem Range.bounds (h : Range n p l r d) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (l:ℝ)/d ≤ val n p u v ∧ val n p u v ≤ (r:ℝ)/d := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.1
  have hs : (0:ℝ) < 2^n := by positivity
  have hl : (l:ℝ)*2^n ≤ (head p-rest p:ℝ)*d := by exact_mod_cast h.2.1
  have hr : (head p+rest p:ℝ)*d ≤ (r:ℝ)*2^n := by exact_mod_cast h.2.2
  have hm := abs_le.mp (variation p hu hv)
  refine ⟨(div_le_div_iff₀ hd hs).mpr ?_,(div_le_div_iff₀ hs hd).mpr ?_⟩
  · exact hl.trans (mul_le_mul_of_nonneg_right (by linarith only [hm.1]) hd.le)
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hm.2]) hd.le).trans hr

end Quartic77.Packed
