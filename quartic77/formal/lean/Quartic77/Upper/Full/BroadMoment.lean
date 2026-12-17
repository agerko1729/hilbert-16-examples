import Quartic77.Upper.Full.BroadSigns
import Quartic77.Upper.Full.GridJoin

/-! Positive lower bounds for the integral of the normalized density.
For the first interval of levels we use two integer polynomials in the
square root of the level to account for the pole contribution. -/
namespace Whole77.Broad
open MidChord.Poly (P ev plus times ev_plus ev_times ev_scale)
open Full77.Level (S Sp)
set_option autoImplicit false
set_option maxHeartbeats 1000000

def power (p : P) : ℕ → P
  | 0 => [1]
  | n+1 => times (power p n) p
def squared : P → P
  | [] => []
  | a::p => a::0::squared p
abbrev factor := MidChord.Poly.scale
def gain (e f : Edge) := plus f.z (factor (-1) e.z)
def margin (d : ℤ) (e f : Edge) := plus (factor (10^9*d^10) (gain e f)) (factor (-S) (power [3,1] 10))
def liftMargin (c : ℤ) (s : Slab) (e f : Edge) :=
  plus (plus (factor (4*10^9*32^10) (squared (gain e f))) (factor (-4*S) (power [0,1] 20)))
    (factor (c*10^9*32^10) (0::squared s.V))

def matched (s : Slab) (e f : Edge) := s.fit ∧ e.t = -1 ∧ f.t = 1 ∧ f.a=factor (-1) e.a
  deriving Decidable
def positive (s : Slab) (e f : Edge) (d : ℤ) (k : ℕ) :=
  matched s e f ∧ 0<d ∧ s.center=3/(d:ℚ) ∧ s.slope=1/(d:ℚ) ∧ s.V=[] ∧ Pos.cert (-1) 1 k (margin d e f)
  deriving Decidable
def firstPositive (s : Slab) (e f : Edge) (k : ℕ) :=
  matched s e f ∧ s.center=0 ∧ s.slope=1/32 ∧
    Pos.cert 1 (2^35) k (liftMargin 0 s e f) ∧ Pos.cert 1 (2^35) k (liftMargin 3 s e f)
  deriving Decidable
noncomputable section

theorem power_ev (p : P) (n : ℕ) (x : ℝ) : ev (power p n) x=(ev p x)^n := by
  induction n with
  | zero => simp [power,ev]
  | succ n ih => rw [power,ev_times,ih,pow_succ]
theorem squared_ev (p : P) (x : ℝ) : ev (squared p) x=ev p (x^2) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [squared,ev,ev,ev,Int.cast_zero,ih];ring
theorem raw_ev (p : P) (x : ℝ) : ev p x=(S:ℝ)*univ p x := by
  rw [univ,mul_div_cancel₀ _ Sp.ne']
theorem gain_ev (e f : Edge) (x : ℝ) : ev (gain e f) x=(S:ℝ)*(univ f.z x-univ e.z x) := by
  rw [gain,ev_plus,factor,ev_scale,raw_ev,raw_ev,Int.cast_neg,Int.cast_one]
  ring

variable {s : Slab} {e f : Edge} {k : ℕ} {h x : ℝ}
theorem Chain.apply_margin (p : Chain s e f) (hc : matched s e f) (hh : h∈strip)
    (he : elevation s x=r h) (hx : |x|≤1) (hr : 1/10^22≤r h)
    (ok : r h^10/10^9 ≤ univ f.z x-univ e.z x+Real.sqrt (r h)*univ s.V x*Real.pi) : Verified h := by
  obtain ⟨fit,lo,hi,amp⟩ := hc
  obtain ⟨L,hl⟩ := Slab.label fit hx
  have hw := p hl he hx hr
  rw [lo,hi,Rat.cast_neg,Rat.cast_one] at hw
  apply Piece.done hh hw
  · change univ f.a x= -univ e.a x
    rw [amp,univ,univ,factor,ev_scale,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div]
  · change r h^10/10^9 ≤ univ f.z x-univ e.z x+Real.sqrt (r h)*L.V*Real.pi
    rwa [hl.2.2.2]

theorem Chain.checked {d : ℤ} (p : Chain s e f) (hc : positive s e f d k) (hh : h∈strip)
    (hr : 1/10^22≤r h) (hl : 2 ≤ (d:ℝ)*r h) (hu : (d:ℝ)*r h≤4) : Verified h := by
  obtain ⟨hm,hd,hc,hs,hv,hp⟩ := hc
  have hd' : (0:ℝ)<d := Int.cast_pos.mpr hd
  let x := (d:ℝ)*r h-3
  have hx : |x|≤1 := by unfold x;rw [abs_le];constructor <;> linarith only [hl,hu]
  have he : elevation s x=r h := by
    rw [elevation,hc,hs]
    push_cast
    unfold x
    field_simp
    ring
  apply p.apply_margin hm hh he hx hr
  have hz := Pos.sound hp hx (by simpa only [Int.cast_neg,Int.cast_one,one_mul] using (abs_le.mp hx).1)
  rw [margin,ev_plus,factor,ev_scale,ev_scale,gain_ev,power_ev,Pos.pair] at hz
  push_cast at hz
  rw [show 3+x=(d:ℝ)*r h by unfold x;ring,mul_pow] at hz
  have hi : 0 ≤ ((S:ℝ)*(d:ℝ)^10)*(10^9*(univ f.z x-univ e.z x)-r h^10) := by
    convert hz using 1; ring
  have hw := nonneg_of_mul_nonneg_right hi (mul_pos Sp (pow_pos hd' 10))
  rw [hv,show univ [] x=0 by simp [univ,ev],mul_zero,zero_mul,add_zero]
  linarith only [hw]

theorem lifted {c : ℤ} {y : ℝ} (hp : Pos.cert 1 (2^35) k (liftMargin c s e f))
    (hl : 1/2^35 ≤ y) (hu : y≤1) (hx : y^2=x) (he : x=32*r h) :
    r h^10/10^9 ≤ univ f.z x-univ e.z x+(c:ℝ)/4*y*univ s.V x := by
  have hz := Pos.sound hp (x:=y) (by rw [abs_le];constructor <;> linarith only [hl,hu])
    (by norm_num;linarith only [hl])
  rw [liftMargin,ev_plus,ev_plus,factor,ev_scale,ev_scale,ev_scale,squared_ev,
    power_ev,Pos.pair,ev,squared_ev,hx,gain_ev,raw_ev] at hz
  push_cast at hz
  rw [zero_add,show y^20=(32*r h)^10 by rw [←he,←hx];ring] at hz
  have hi : 0 ≤ (S:ℝ)*(4*10^9*32^10*((univ f.z x-univ e.z x)+(c:ℝ)/4*y*univ s.V x-r h^10/10^9)) := by
    convert hz using 1; ring
  have hb := nonneg_of_mul_nonneg_right hi Sp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hb (by norm_num))

theorem Chain.checkedFirst (p : Chain s e f) (hc : firstPositive s e f k) (hh : h∈strip)
    (hr : 1/10^22≤r h) (hu : 32*r h≤1) : Verified h := by
  obtain ⟨hm,hc,hs,hp,hq⟩ := hc
  let x := 32*r h
  let y := Real.sqrt x
  have hx : 0 ≤ x := by unfold x;linarith only [hr]
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hyx : y^2=x := Real.sq_sqrt hx
  have hu' : |x|≤1 := by rw [abs_of_nonneg hx];exact hu
  have hl : 1/2^35 ≤ y := by
    apply (sq_le_sq₀ (by positivity) hy).mp
    rw [hyx]
    unfold x
    linarith only [hr]
  have hu'' : y≤1 := by
    apply (sq_le_sq₀ hy (by norm_num)).mp
    rw [hyx,one_pow];exact hu
  have he : elevation s x=r h := by rw [elevation,hc,hs];push_cast;unfold x;ring
  apply p.apply_margin hm hh he hu' hr
  rcases le_total 0 (univ s.V x) with hv|hv
  · have hb := lifted hp hl hu'' hyx (show x=32*r h from rfl)
    rw [Int.cast_zero,zero_div,zero_mul,zero_mul,add_zero] at hb
    exact hb.trans (le_add_of_nonneg_right (by positivity))
  have hb := lifted hq hl hu'' hyx (show x=32*r h from rfl)
  rw [Int.cast_ofNat] at hb
  have hs' : 4*Real.sqrt (r h) ≤ 3/4*y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (hcompressed hh).le,hyx]
    unfold x
    linarith only [hr]
  have ht := mul_le_mul_of_nonpos_right
    ((mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Real.sqrt_nonneg (r h))).trans hs') hv
  linarith only [hb,ht]

end
end Whole77.Broad
