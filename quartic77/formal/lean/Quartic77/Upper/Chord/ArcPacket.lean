import Quartic77.Upper.Chord.ArcParams
import Quartic77.Upper.Chord.ArcPanel

/-! # Bivariate polynomial tests for a contour panel -/
namespace Low77.Arc
open Quartic77.Packed
open Quartic77.Chord (M)

structure Packet where
  gain : ℕ
  z : Poly
  p : Poly
  U : Poly
  W : Poly
  IU : Poly
  IW : Poly

def Packet.coord (w : Packet) (i : Bool) := if i then w.U else w.W
def Packet.prim (w : Packet) (i : Bool) := if i then w.IU else w.IW

def Packet.gainP (w : Packet) :=
  plus (scale [w.gain] w.z) (scale [11156] (Quartic77.Packed.diff w.z))

def Packet.trans (w : Packet) (n : ℕ) :=
  let g : Grid := ⟨2*n+28,1 + width w.z + width w.p⟩
  let f := exactP g n
  f w.z * f (Quartic77.Packed.diff w.p) + (f w.p * f (Quartic77.Packed.diff w.z)).factor 2789

def Packet.relation (w : Packet) (n : ℕ) (i : Bool) :=
  let g : Grid := ⟨3*n+20,1 + max (max (width w.z) (width w.p)) (2*width (w.coord i))⟩
  let f := exactP g n
  let c := codeC g n i
  let x := f (w.coord i)
  c * f w.z - f w.p - (c - Quartic77.Packed.unit g 1 + coded g n i * (x*x))

def Packet.dens (w : Packet) (n : ℕ) (i : Bool) :=
  let a := width w.z
  let g : Grid := ⟨4*n+45,1 + a + max (max a (width w.p) + width (Quartic77.Packed.diff (w.prim i)))
    (a + width (Quartic77.Packed.diff (w.coord i)))⟩
  let f := exactP g n
  let c := codeC g n i
  let z := f w.z
  let p := f w.p
  let y := f (Quartic77.Packed.diff (w.prim i))
  let x := f (Quartic77.Packed.diff (w.coord i))
  (z * (c*z + p.factor 2789) * y).factor 2 - codeH n i z * x

def Packet.axis (w : Packet) (r : Bool) (n b : ℕ) (i : Bool) :=
  let a : ℤ := if r then 100 else 100000
  Range n (Quartic77.Packed.diff (w.coord i)) (-2) 2 1 ∧ Range n (Quartic77.Packed.diff (w.prim i)) (-a) a 1 ∧
    (w.relation n i).Small b ∧ (w.dens n i).Small (b-20)
  deriving Decidable

def Packet.ok (w : Packet) (r : Bool) (n b : ℕ) :=
  Range n w.z (if r then 70 else 4) 150 100 ∧ Range n w.p (-2) 2 1 ∧
    Range n w.gainP 0 (10^6) 1 ∧ (w.trans n).Small b ∧ w.axis r n b true ∧ w.axis r n b false
  deriving Decidable

noncomputable section
variable {n b : ℕ} {u v : ℝ} {r : Bool} {w : Packet}

def Packet.path (w : Packet) (n : ℕ) (u : ℝ) : Path :=
  ⟨val n w.z u, val n w.p u,fun i => val n (w.coord i) u,fun i => val n (w.prim i) u⟩

private theorem gain_val (w : Packet) (n : ℕ) (u v : ℝ) :
    val n w.gainP u v = w.gain*val n w.z u v+4*2789*val n (Quartic77.Packed.diff w.z) u v := by
  simp only [Packet.gainP,val,eval_plus,eval_scale,MidChord.Poly.ev,Int.cast_natCast,Int.cast_ofNat]
  ring

private theorem trans_fit (w : Packet) (n : ℕ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Fits u v (w.trans n) (val n w.z u v * val n (Quartic77.Packed.diff w.p) u v +
      2789*val n w.p u v*val n (Quartic77.Packed.diff w.z) u v) := by
  let g : Grid := ⟨2*n+28,1 + width w.z + width w.p⟩
  have h (p : Poly) := Fits.exactP g n p u v
  have hh := ((h w.z).mul (h (Quartic77.Packed.diff w.p)) hu hv).add
    (((h w.p).mul (h (Quartic77.Packed.diff w.z)) hu hv).factor 2789)
  rw [Int.cast_ofNat,←mul_assoc] at hh
  exact hh

private theorem relation_fit (w : Packet) (hn : (2:ℤ)^n ≤ M) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (i : Bool) : Fits u v (w.relation n i)
    (C i * val n w.z u v-val n w.p u v-(C i-1+d i*(val n (w.coord i) u v)^2)) := by
  let g : Grid := ⟨3*n+20,1 + max (max (width w.z) (width w.p)) (2*width (w.coord i))⟩
  have h (p : Poly) := Fits.exactP g n p u v
  have x := h (w.coord i)
  have c := codeC_fit (g:=g) (u:=u) (v:=v) hn i
  have d' := coded_fit (g:=g) (u:=u) (v:=v) hn i
  have hh := ((c.mul (h w.z) hu hv).sub (h w.p)).sub
    ((c.sub (Fits.unit g 1 _ _)).add (d'.mul (x.mul x hu hv) hu hv))
  rw [Int.cast_one,←pow_two] at hh
  exact hh

private theorem dens_fit (w : Packet) (hn : (2:ℤ)^n ≤ M) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (i : Bool) : Fits u v (w.dens n i) (2*(den i (val n w.z u v) (val n w.p u v) *
      val n (Quartic77.Packed.diff (w.prim i)) u v - H i (val n w.z u v) * val n (Quartic77.Packed.diff (w.coord i)) u v)) := by
  let a := width w.z
  let g : Grid := ⟨4*n+45,1 + a + max (max a (width w.p) + width (Quartic77.Packed.diff (w.prim i)))
    (a + width (Quartic77.Packed.diff (w.coord i)))⟩
  have h (p : Poly) := Fits.exactP g n p u v
  have z := h w.z
  have hp := (h w.p).factor 2789
  have c := codeC_fit (g:=g) (u:=u) (v:=v) hn i
  have hh := z.mul ((c.mul z hu hv).add hp) hu hv
  have he := ((hh.mul (h (Quartic77.Packed.diff (w.prim i))) hu hv).factor 2).sub
    ((codeH_fit hn hu hv i z).mul (h (Quartic77.Packed.diff (w.coord i))) hu hv)
  simp only [Int.cast_ofNat] at he
  rw [den,mul_sub,←mul_assoc 2 (H i _)]
  exact he

private theorem relax (b : ℕ) : (1:ℝ)/2^(b-20) ≤ 2*10^6*(1/2^b) := by
  have h : (2:ℝ)^b ≤ 2^(b-20+20) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at h
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,pow_pos (by norm_num : (0:ℝ)<2) (b-20)]

theorem Packet.sound (hp : w.ok r n b) (hn : (2:ℤ)^n ≤ M) (hu : |u| ≤ 1) :
    Panel r (w.path n u) w.gain (1/2^b) := by
  obtain ⟨hz,hs,hg,hr,ht,hf⟩ := hp
  have hi (i : Bool) : w.axis r n b i := by cases i <;>assumption
  have he (v : ℝ) (hv : v ∈ unit) : |v| ≤ 1 := abs_le.mpr hv
  have z (v : ℝ) (hv : v ∈ unit) : minZ r ≤ val n w.z u v ∧ val n w.z u v ≤ 3/2 := by
    have hb := hz.bounds hu (he _ hv)
    cases r <;> norm_num [minZ] at hb ⊢ <;> exact hb
  have tr : Transport (val n w.z u) (val n w.p u) w.gain (1/2^b) := by
    refine ⟨fun v _ => (val_der n w.z u v).differentiableAt,
      fun v _ => (val_der n w.p u v).differentiableAt,fun v hv => (floor_minZ r).trans (z v hv).1,?_,?_⟩
    · intro v hv
      have hm := (hg.bounds hu (he _ hv)).1
      rw [Int.cast_zero,zero_div,gain_val] at hm
      rwa [(val_der n w.z u v).deriv]
    · intro v hv
      rw [(val_der n w.z u v).deriv,(val_der n w.p u v).deriv]
      exact (trans_fit w n hu (he _ hv)).small hu (he _ hv) hr
  refine ⟨tr,fun v hv => (z v hv).1,fun v hv => (z v hv).2,?_,
    fun i v _ => (val_der n (w.coord i) u v).differentiableAt,
    fun i v _ => (val_der n (w.prim i) u v).differentiableAt,?_,?_,?_,?_⟩
  · intro v hv
    have hx := hs.bounds hu (he _ hv)
    change |val n w.p u v| ≤ 2
    norm_num at hx
    exact abs_le.mpr hx
  · intro i v hv
    have hx := (hi i).1.bounds hu (he _ hv)
    change |deriv (val n (w.coord i) u) v| ≤ 2
    rw [(val_der _ _ _ _).deriv]
    norm_num at hx
    exact abs_le.mpr hx
  · intro i v hv
    have hx := (hi i).2.1.bounds hu (he _ hv)
    change |deriv (val n (w.prim i) u) v| ≤ _
    rw [(val_der _ _ _ _).deriv]
    cases r <;> norm_num [maxI] at hx ⊢ <;> exact abs_le.mpr hx
  · exact fun i v hv => (relation_fit w hn hu (he _ hv) i).small hu (he _ hv) (hi i).2.2.1
  · intro i v hv
    have hx := ((dens_fit w hn hu (he _ hv) i).small hu (he _ hv) (hi i).2.2.2).trans (relax b)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    change |den i _ _ * deriv (val n (w.prim i) u) v-H i _ * deriv (val n (w.coord i) u) v| ≤ _
    rw [(val_der _ _ _ _).deriv,(val_der _ _ _ _).deriv]
    exact (mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ)<2)).mp (by
      rw [←mul_assoc];exact hx)

end
end Low77.Arc
