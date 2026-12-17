import Quartic77.Macro.PackDensity

/-! # Arithmetic on the full central arc -/
namespace Low77.Packed
open Turn Model Quartic77.Fixed
set_option autoImplicit false

structure ArcData where
  r : Model
  q : Model
  k : Model
structure ArcData.Fit (a : ArcData) (t F : ℝ) : Prop where
  r : Fits t a.r (Turn.R F)
  q : Fits t a.q (Qj F true)
  k : Fits t a.k (Kj F true)

def mag2 (c : Coeff) (i : Bool) (r n z k : Model) :=
  (if i then c.C true*r + k*sum n n2789 else 1-c.C false+c.C false*z-k) * c.invD

def kern (w : Coeff) (a : ArcData) (i v : Bool) (s : Model) :=
  let n := (1 - s*s).localize
  let z := a.r*n
  let iz := z.recip
  let k := a.k * power (a.q*iz) n2789
  let im := (mag2 w i a.r n z k).root
  let f := a.r * (if i then 1 else s) * w.invD * im * (iz*iz)
  if v then f*polyM w i z (k*w.invC i*iz) else f*polyH w i z

def arc (w : Coeff) (a : ArcData) (v : Bool) (s : Model) :=
  kern w a true v s - kern w a false v s

noncomputable section
variable {w : Coeff} {a : ArcData} {t F s : ℝ}

theorem mag_fit (h : w.Fit t) (ha : a.Fit t F) (ht : |t| ≤ 1)
    {n z k : Model} (hn : Fits t n (N s)) (hz : Fits t z (Turn.z F s))
    (hk : Fits t k (kap F s)) (i : Bool) :
    Fits t (mag2 w i a.r n z k) (if i then V2 F s else D2 F s) := by
  have he := hn.sum ht n2789
  rw [e2789] at he
  cases i
  · change Fits _ _ (D2 F s)
    rw [D2,div_eq_mul_inv,← one_div]
    exact (((Fits.one.sub (h.C false)).add ((h.C false).mul hz ht)).sub hk).mul h.invD ht
  · change Fits _ _ (V2 F s)
    rw [V2,div_eq_mul_inv,← one_div]
    exact (((h.C true).mul ha.r ht).add (hk.mul he ht)).mul h.invD ht

theorem kern_fit (hg : Regular F) (hs : |s| ≤ y F true) (ht : |t| ≤ 1)
    (h : w.Fit t) (ha : a.Fit t F) {u : Model} (hu : Fits t u s) (i v : Bool) :
    Fits t (kern w a i v u) (kernel i v F s) := by
  have hb := hg.high.span.interior hs
  let n := (1-u*u).localize
  let z := a.r*n
  let iz := z.recip
  let k := a.k * power (a.q*iz) n2789
  have hn : Fits t n (N s) := by
    rw [N,pow_two]
    exact (Fits.one.sub (hu.mul hu ht)).localize
  have hz : Fits t z (Turn.z F s) := ha.r.mul hn ht
  have he : Fits t iz (1/Turn.z F s) := hz.recip ht (hg.z_low hs)
  have hk : Fits t k (kap F s) := by
    have hq := (ha.q.mul he ht).power ht n2789
    rw [e2789,mul_one_div] at hq
    rw [hb.k_top hg.high.span.good]
    exact ha.k.mul hq ht
  have hm := (mag_fit h ha ht hn hz hk i).root ht (hg.mag_low hs i)
  change Fits _ _ (1/mag i F s) at hm
  have hd : Fits t (if i then 1 else u) (sec i s) := by cases i <;> first | exact hu | exact Fits.one
  have hf := (((ha.r.mul hd ht).mul h.invD ht).mul hm ht).mul (he.mul he ht) ht
  have hh : Turn.R F * sec i s * (1 / d false) * (1 / mag i F s) *
      (1 / Turn.z F s * (1 / Turn.z F s)) =
      Turn.R F * sec i s / (d false * mag i F s * (Turn.z F s)^2) := by
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,←inv_pow]
    ring
  rw [hh] at hf
  cases v
  · exact hf.mul (h.polyH ht i hz) ht
  · have hu' := (hk.mul (h.invC i) ht).mul he ht
    have hp : kap F s*(1/C i)*(1/Turn.z F s) = 1-rho i (Turn.z F s) (kap F s) := by
      rw [rho,sub_sub_cancel,mul_one_div,mul_one_div,div_div]
    rw [hp] at hu'
    have hv := h.polyM ht i hz hu'
    rw [sub_sub_cancel] at hv
    exact hf.mul hv ht

theorem arc_fit (hg : Regular F) (hs : |s| ≤ y F true) (ht : |t| ≤ 1)
    (h : w.Fit t) (ha : a.Fit t F) {u : Model} (hu : Fits t u s) (v : Bool) :
    Fits t (arc w a v u) (integrand v F s) :=
  (kern_fit hg hs ht h ha hu true v).sub (kern_fit hg hs ht h ha hu false v)

end
end Low77.Packed
