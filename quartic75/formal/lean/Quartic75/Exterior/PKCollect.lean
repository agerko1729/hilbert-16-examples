import Quartic75.Exterior.PKValid
import Quartic75.Center.WCCollect

/-! # Addition of adjoining panels with integer integrals -/
namespace PKChord.Cert
open PKChord.Panel
open MidChord.Poly MidChord.Poly.Model
open WideChord.Check (integral val_add)
noncomputable section
set_option autoImplicit false
variable {sym : Bool} {n m k : ℕ} {r₀ u₀ a b c ji jm jf i j : ℤ}

def Sum (r₀ u₀ : ℤ) (k : ℕ) (sym : Bool) (n : ℕ) (a b ji jf i : ℤ) :=
  ASum (ell r₀) (val u₀) (1/10^k) sym n (val a) (val b) (val ji) (val jf) (val i)

theorem ArcData.Valid.one {s : ArcData} (h : s.Valid r₀ u₀ k sym) (hp : 0 < tauR r₀)
    (he : integral s.prim = i) : Sum r₀ u₀ k sym 1 s.a s.b s.ji s.jf i := by
  rw [← he]
  exact h.sum hp

theorem join (u : Sum r₀ u₀ k sym n a b ji jm i) (v : Sum r₀ u₀ k sym m b c jm jf j) :
    Sum r₀ u₀ k sym (n+m) a c ji jf (i+j) := by
  unfold Sum
  rw [val_add]
  exact ASum.add u v

theorem Sum.replace {m : ℤ} (h : Sum r₀ u₀ k sym n a b ji jf i)
    (hm : i = m) : Sum r₀ u₀ k sym n a b ji jf m := hm ▸ h

theorem Sum.initial (h : Sum r₀ u₀ k true n 0 b S jf i) :
    ASum (ell r₀) (val u₀) (1/10^k) true n 0 (val b) 1 (val jf) (val i) := by
  unfold Sum at h
  have h1 : val S = 1 := div_self Sp.ne'
  have h0 : val 0 = 0 := by rw [val,Int.cast_zero,zero_div]
  simpa only [h0,h1] using h

end
end PKChord.Cert
