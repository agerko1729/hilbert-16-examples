import Quartic77.Upper.Exterior.PackedError
import Quartic77.Upper.Exterior.SlopeRoot

/-! # Compressed dyadic coefficients of the divided derivative -/
namespace Lower77.Coeff
open Quartic77.Fixed Quartic77.Packed
open Early77.Cert.Fine
open Low77.Fractions (sl sr y0 y1 y2 y3 y4 Z0)
open Fine77 (Fit mF gF a0F a1F a2F a3F a4F a5F oneF twoF threeF)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option exponentiation.threshold 1280
set_option Elab.async false

variable {g : Grid} {x u v : ℝ}

def pick (g : Grid) (c : ℤ) := constant g 190 c 1

private theorem picked {I : _root_.Dyadic.Box} {c : ℤ} (h : Fit I x)
    (hl : (c-1)*2^1010 ≤ I.lo ∧ I.hi ≤ (c+1)*2^1010) : Fits u v (pick g c) x := by
  have hc := h.mono ⟨(c-1)*2^1010,(c+1)*2^1010⟩ hl
  change (↑((c-1)*2^1010:ℤ):ℝ) ≤ ↑((2:ℤ)^1200)*x ∧
    (↑((2:ℤ)^1200):ℝ)*x ≤ (↑((c+1)*2^1010:ℤ):ℝ) at hc
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_one] at hc
  rw [show (2:ℝ)^1200=2^190*2^1010 from pow_add (2:ℝ) 190 1010,mul_right_comm _ _ x] at hc
  have hp : (0:ℝ) < 2^1010 := by positivity
  apply Fits.constant
  simp only [abs_le,Int.cast_one]
  exact ⟨by linarith only [le_of_mul_le_mul_right hc.1 hp],
    by linarith only [le_of_mul_le_mul_right hc.2 hp]⟩

noncomputable def N1 := y1+2*(Data.g:ℝ)*(Chart.m-1)+2*sl*Chart.m*Z0
noncomputable def N3 := y3-2*sl*Chart.m
noncomputable def N (x : ℝ) := y0+x*(N1+x*(y2+x*(N3+x*y4)))

theorem Q_poly (x : ℝ) : Q x = Z0-x^2 := by
  rw [Z0,Low77.Q_eq,Low77.Q_eq]
  ring

theorem density_eq (x : ℝ) (hq : 0 < Q x) (hp : x < Low77.epX true) :
    density x = N x/(Q x)^2 + (sl-sr)/(Low77.epX true-x) := by
  unfold density Early77.regular Low77.Fractions.S N N1 N3 Q'
  field_simp [hq.ne',(sub_pos.mpr hp).ne']
  rw [Q_poly]
  ring

def cp (g : Grid) := pick g (1590016235895542381563036749924037215004575446821102190397)
theorem fp : Fits u v (cp g) (p) := picked (Fine77.pF) (by decide +kernel)

def cq (g : Grid) := pick g (16464100754661547181854725853063401557079844742057179471795)
theorem fq : Fits u v (cq g) (q) := picked (Fine77.qF) (by decide +kernel)

def cZ0 (g : Grid) := pick g (1443228134311855644337347836146947714170884428551953159807)
theorem fZ0 : Fits u v (cZ0 g) (Z0) := picked (Z0F) (by decide +kernel)

def cK0 (g : Grid) := pick g (394175166518753482214844312583894307227390418718480575643)
theorem fK0 : Fits u v (cK0 g) (K 0) := picked (Fine77.k0F) (by decide +kernel)

def cK1 (g : Grid) := pick g (2772108491342893199748836579171016394753865043546589632103)
theorem fK1 : Fits u v (cK1 g) (2*Quartic77.Fixed.Dyadic.Contact.b) := picked (twoF.mul Fine77.bF) (by decide +kernel)

def cK2 (g : Grid) := pick g (3424244009303554505629046043431538930639827342044382048673)
theorem fK2 : Fits u v (cK2 g) (Quartic77.Fixed.Dyadic.Contact.a) := picked (Fine77.aF) (by decide +kernel)

def cep (g : Grid) := pick g (1464040988151902411446672507876103878484155967974463578941)
theorem fep : Fits u v (cep g) (Low77.epX true) := picked (Fine77.EF true) (by decide +kernel)

def csd (g : Grid) := pick g (104522918982318177735679698081939022646726972003713213036387)
theorem fsd : Fits u v (csd g) (sl-sr) := picked (slF.sub srF) (by decide +kernel)

def cu0 (g : Grid) := pick g (49538677338093449494007157140945992832699502527768728323220)
theorem fu0 : Fits u v (cu0 g) ((Chart.m-1)*(Data.a3:ℝ)) := picked ((mF.sub oneF).mul a3F) (by decide +kernel)

def cu1 (g : Grid) := pick g (-109239241683393727006798439314362939181449243904801299474069)
theorem fu1 : Fits u v (cu1 g) (Chart.m*(Data.a4:ℝ)) := picked (mF.mul a4F) (by decide +kernel)

def cu2 (g : Grid) := pick g (60221161427499114080756466774063705084236874186373166055732)
theorem fu2 : Fits u v (cu2 g) ((Chart.m+3/2)*(Data.a5:ℝ)) := picked ((mF.add (threeF.div twoF (by decide +kernel))).mul a5F) (by decide +kernel)

def cw0 (g : Grid) := pick g (2030339980067563482664916916754502674479929905244614620110061)
theorem fw0 : Fits u v (cw0 g) ((Chart.m-1)*(Data.a0:ℝ)) := picked ((mF.sub oneF).mul a0F) (by decide +kernel)

def cw1 (g : Grid) := pick g (18860247036030955120086898484661877232176673471246831801483870)
theorem fw1 : Fits u v (cw1 g) (Chart.m*(Data.a1:ℝ)) := picked (mF.mul a1F) (by decide +kernel)

def cw2 (g : Grid) := pick g (4379063098149133167870942596365248283533405716944222077059072)
theorem fw2 : Fits u v (cw2 g) ((Chart.m+3/2)*(Data.a2:ℝ)) := picked ((mF.add (threeF.div twoF (by decide +kernel))).mul a2F) (by decide +kernel)

def cn0 (g : Grid) := pick g (-93191107293879578192212657973942705740303018613429681856430)
theorem fn0 : Fits u v (cn0 g) (y0) := picked (y0F) (by decide +kernel)

def cn1 (g : Grid) := pick g (7719848811448078169012717446082262021783894997594963695592359)
theorem fn1 : Fits u v (cn1 g) (N1) := picked ((y1F.add ((twoF.mul gF).mul (mF.sub oneF))).add (((twoF.mul slF).mul mF).mul Z0F)) (by decide +kernel)

def cn2 (g : Grid) := pick g (98000376898390569107034506841955121770268285711224665965261)
theorem fn2 : Fits u v (cn2 g) (y2) := picked (y2F) (by decide +kernel)

def cn3 (g : Grid) := pick g (-4703670283336239722154956894489298691583039415724035753812990)
theorem fn3 : Fits u v (cn3 g) (N3) := picked (y3F.sub ((twoF.mul slF).mul mF)) (by decide +kernel)

def cn4 (g : Grid) := pick g (408649351075688121260230755940192346254875810555303737093)
theorem fn4 : Fits u v (cn4 g) (y4) := picked (y4F) (by decide +kernel)

end Lower77.Coeff
