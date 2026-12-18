import Quartic77.Model.Periods

/-!
# Rational windows and their certificates

Twenty ordinary windows and nine short cap windows are checked by
integer translation. The tenth cap window uses the direct derivative
of the quadratic factor times the twenty-first power.
-/

namespace Quartic77.Tangency
open Set

def allowances : Fin 20 → ℤ :=
  ![7,7,7,7,7,7,7,7,7,7,7,7,7,16,48,120,480,1800,16000,65536]

def ordinaryWindow (i : Fin 20) : Window :=
  ⟨100*(i.val+1), 6, i.val % 2 == 1, allowances i⟩

def innerCenters : Fin 9 → ℤ := ![126,257,426,649,948,1373,2041,3301,6901]

def innerWindow (i : Fin 9) : Window :=
  ⟨innerCenters i, 6, i.val % 2 == 1, if i.val < 5 then 10^4 else if i.val < 7 then 10^9 else 10^17⟩

def outerWindow : Window := ⟨1890,21,true,10^13⟩

set_option maxRecDepth 100000 in
private theorem ordinary_check : ∀ i : Fin 20, valid pNum pDen (ordinaryWindow i) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem inner_check : ∀ i : Fin 9, valid hNum hDen (innerWindow i) := by
  decide +kernel

theorem ordinary_tests (i : Fin 20) {D : ℝ} (lo : 3060000 ≤ D) :
    Tests (ordinaryWindow i) (ordinary D) :=
  tests_of_valid lo (ordinary_check i)

theorem inner_tests (i : Fin 9) {D : ℝ} (lo : 3060000 ≤ D) :
    Tests (innerWindow i) (inner D) :=
  tests_of_valid lo (inner_check i)

theorem ordinary_domain (i : Fin 20) :
    1/25 < (ordinaryWindow i).left ∧ (ordinaryWindow i).right < 1 := by
  have h : ∀ j : Fin 20, 90 < (ordinaryWindow j).center ∧
      (ordinaryWindow j).center < 2094 := by decide +kernel
  have hg : 90 < ((ordinaryWindow i).center:ℝ) ∧
      ((ordinaryWindow i).center:ℝ) < 2094 := by exact_mod_cast h i
  simp only [Window.left, Window.right, Window.atUnit, show (ordinaryWindow i).radius = 6 from rfl]
  norm_num
  constructor <;> linarith only [hg.1,hg.2]

theorem inner_domain (i : Fin 9) :
    1/25 < (innerWindow i).left ∧ (innerWindow i).right < 4 := by
  have h : ∀ j : Fin 9, 90 < (innerWindow j).center ∧
      (innerWindow j).center < 8394 := by decide +kernel
  have hg : 90 < ((innerWindow i).center:ℝ) ∧
      ((innerWindow i).center:ℝ) < 8394 := by exact_mod_cast h i
  simp only [Window.left, Window.right, Window.atUnit, show (innerWindow i).radius = 6 from rfl]
  norm_num
  constructor <;> linarith only [hg.1,hg.2]

/-- Allow for a small coefficient times a high power of the argument. -/
theorem ordinary_tolerance (i : Fin 20) {x : ℝ}
    (hx : x ∈ Icc (ordinaryWindow i).left (ordinaryWindow i).right) :
    2/10^10 + (2/10^6)*x^20 < (ordinaryWindow i).tol := by
  have h : ∀ j : Fin 20, 2*2100^20 + 20000*((ordinaryWindow j).center+6)^20 <
      (ordinaryWindow j).tolerance * 2100^20 := by decide +kernel
  let w := ordinaryWindow i
  have hr : 2*2100^20 + 20000*((w.center : ℝ)+6)^20 <
      (w.tolerance:ℝ) * 2100^20 := by exact_mod_cast h i
  have hp : 0 ≤ x := by linarith only [(ordinary_domain i).1,hx.1]
  have hq : 2100*x ≤ (w.center:ℝ)+6 := by
    have hh := hx.2
    change x ≤ ((w.center : ℝ) + (6:ℤ)*1) / 2100 at hh
    norm_num at hh
    linarith only [hh]
  have hf := pow_le_pow_left₀ (by positivity : 0 ≤ 2100*x) hq 20
  rw [mul_pow] at hf
  change 2/10^10 + (2/10^6)*x^20 < (w.tolerance:ℝ)/10^10
  linarith only [hf,hr]

theorem inner_tolerance (i : Fin 9) {x : ℝ}
    (hx : x ∈ Icc (innerWindow i).left (innerWindow i).right) :
    (x ≤ 46/100 ∧ (innerWindow i).tol = 1/10^6) ∨
    (x ≤ 98/100 ∧ (innerWindow i).tol = 1/10) ∨
    (x ≤ 33/10 ∧ (innerWindow i).tol = 10^7) := by
  have h : ∀ j : Fin 9,
      ((innerWindow j).center ≤ 960 ∧ (innerWindow j).tolerance = 10^4) ∨
      ((innerWindow j).center ≤ 2052 ∧ (innerWindow j).tolerance = 10^9) ∨
      ((innerWindow j).center ≤ 6924 ∧ (innerWindow j).tolerance = 10^17) := by decide +kernel
  have hh := hx.2
  change x ≤ (((innerWindow i).center:ℝ) + (6:ℤ)*1) / 2100 at hh
  norm_num at hh
  rcases h i with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hl : ((innerWindow i).center:ℝ) ≤ 960 := by exact_mod_cast ha
    left; exact ⟨by linarith only [hl,hh], by rw [Window.tol,hb]; norm_num⟩
  · have hl : ((innerWindow i).center:ℝ) ≤ 2052 := by exact_mod_cast ha
    right; left; exact ⟨by linarith only [hl,hh], by rw [Window.tol,hb]; norm_num⟩
  · have hl : ((innerWindow i).center:ℝ) ≤ 6924 := by exact_mod_cast ha
    right; right; exact ⟨by linarith only [hl,hh], by rw [Window.tol,hb]; norm_num⟩

theorem ordinary_separated {i j : Fin 20} (h : i < j) :
    (ordinaryWindow i).right < (ordinaryWindow j).left := by
  apply Window.separated
  unfold ordinaryWindow
  dsimp
  omega

theorem inner_separated {i j : Fin 9} (h : i < j) :
    (innerWindow i).right < (innerWindow j).left := by
  have hh : ∀ i j : Fin 9, i < j → innerCenters i + 6 < innerCenters j - 6 := by
    decide +kernel
  exact Window.separated _ _ (hh i j h)

theorem outer_endpoints :
    outerWindow.left = 89/100 ∧ outerWindow.right = 91/100 ∧
    outerWindow.dir = 1 ∧ outerWindow.tol = 1000 := by
  norm_num [Window.left,Window.right,Window.dir,Window.tol,Window.atUnit,outerWindow,IntPoly.direction]

structure Range (D C : ℝ) : Prop where
  dl : 3060000 ≤ D
  du : D ≤ 3080000
  cl : 7200000 ≤ C
  cu : C ≤ 7300000

theorem outer_tests {D C : ℝ} (h : Range D C) : Tests outerWindow (outer D C) := by
  obtain ⟨el,er,ed,et⟩ := outer_endpoints
  refine ⟨by rw [el,er]; norm_num, by rw [et]; norm_num,
    fun x => (outer_deriv D C x).differentiableAt, ?_, ?_, ?_⟩
  · rw [ed,el,et,one_mul,outer]
    norm_num
    linarith only [h.dl,h.cu]
  · rw [ed,er,et,one_mul,outer]
    norm_num
    linarith only [h.du,h.cl]
  · intro x hx
    rw [ed,et,one_mul,(outer_deriv D C x).deriv]
    rw [el] at hx
    have ht (k : ℕ) : (89/100:ℝ)^k ≤ x^k := pow_le_pow_left₀ (by norm_num) hx.1 k
    have hi : (1/20:ℝ) ≤ x^20 := le_trans (by norm_num) (ht 20)
    have hj : (79/100:ℝ) ≤ x^2 := le_trans (by norm_num) (ht 2)
    have he := mul_le_mul h.cl hj (by norm_num) (by linarith only [h.cl])
    have hm : 1000000 ≤ 23*C*x^2 - 40*D := by linarith only [h.du,he]
    have hm' := mul_le_mul hi hm (by norm_num) (by linarith only [hi])
    linarith only [hm']

end Quartic77.Tangency
