import Quartic75.Medium.LNEnergyLip
import Quartic75.Medium.LNCtrl

/-! # Uniform value and derivative bounds for the rescaled energy -/
namespace Mid75.Energy
open Quartic75 Geom
noncomputable section
local notation "nu" => (Data.nu:ℝ)

theorem tile0 : tile 0 0 := by norm_num [tile]
theorem B0 : B false 0 0 = 0 := by
  have h : F false 0 0 = Chart.T := by
    simp only [F,point,mul_zero,sub_zero,add_zero,Bool.false_eq_true,if_false]
    exact Dyadic.Contact.xi_height
  rw [B,h,sub_self,zero_div]

private theorem log_lip {x y : ℝ} (hx : 1/10 ≤ x) (hy : 1/10 ≤ y) :
    |Real.log x-Real.log y| ≤ 10*|x-y| := by
  have half {x y : ℝ} (hx : 1/10 ≤ x) (hy : 1/10 ≤ y) :
      Real.log x-Real.log y ≤ 10*|x-y| := by
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    calc
      _ ≤ x/y-1 := by
        rw [← Real.log_div hx'.ne' hy'.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hx' hy')
      _ = (x-y)/y := by rw [sub_div,div_self hy'.ne']
      _ ≤ |(x-y)/y| := le_abs_self _
      _ ≤ |x-y|/(1/10) := divide (le_refl _) hy (by norm_num)
      _ = _ := by ring
  have h := half hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith only [h],half hx hy⟩

variable {b b' : Bool} {X t Y s : ℝ}

theorem B_lip (h : tile X t) (h' : tile Y s) :
    |B b X t-B b' Y s| ≤ 10^47*gap X t Y s := by
  have hd := gap_nonneg X t Y s
  obtain ⟨hz,hl⟩ := conic_pair (b:=b) (b':=b') h h'
  obtain ⟨hQ,_,hK,_⟩ := range (b:=b) h
  obtain ⟨hQ',_,hK',_⟩ := range (b:=b') h'
  have q := log_lip (by linarith only [hQ] : 1/10 ≤ Z X t)
    (by linarith only [hQ'] : 1/10 ≤ Z Y s)
  have k := log_lip hK hK'
  have hf : |F b X t-F b' Y s| ≤ 30*gap X t Y s := by
    rw [F_eq,F_eq,show ∀ x y z w : ℝ, x+nu*y-(z+nu*w)=(x-z)+nu*(y-w) by intros; ring]
    exact (plus q (prod nc k)).trans (by linarith only [hz.close,hl.close])
  have ha : 1/10^44 ≤ a^2 := by
    convert pow_le_pow_left₀ (show (0:ℝ) ≤ 1/10^22 by norm_num) a_bounds.1.le 2 using 1
    norm_num
  rw [show B b X t-B b' Y s = -((F b X t-F b' Y s)/a^2) by unfold B; ring,abs_neg]
  exact (divide hf ha (by norm_num)).trans (by linarith only [hd])

theorem origin (b : Bool) : |B b 0 0| ≤ 1/10^6 := by
  have h := B_lip (b:=b) (b':=false) tile0 tile0
  simp only [B0,sub_zero,gap,abs_zero,mul_zero,add_zero] at h
  linarith only [h,tiny_le 60 (by decide)]

theorem ctrl0 : Val B (10^120) := by
  refine ⟨by positivity,?_,?_⟩
  · intro b X t h
    have h0 := B_lip (b:=b) (b':=false) h tile0
    have h1 := gap_le X t 0 0
    rw [B0,sub_zero] at h0
    simp only [sub_zero] at h1
    linarith only [h0,h1,h.1,h.2,tiny_small]
  · intro b b' X t Y s h h'
    exact (B_lip h h').trans
      (mul_le_mul (by norm_num) (gap_le _ _ _ _) (gap_nonneg _ _ _ _) (by positivity))

theorem tau_size (i : Bool) : |tau i| ≤ 1 := by
  cases i
  · exact (abs_neg _).le.trans (a_size.trans (by norm_num))
  · norm_num [tau]

theorem scale_size (i : Bool) : |-(tau i/a)| ≤ 10^22 := by
  rw [abs_neg]
  exact (divide (tau_size i) a_bounds.1.le (by norm_num)).trans (by norm_num)

theorem grad_pair (h : tile X t) (h' : tile Y s) (i : Bool) :
    Tight (gap X t Y s) (10^24) (10^26) (grad b i X t) (grad b' i Y s) :=
  ((Tight.equal (scale_size i)).mul (Fgrad_pair h h' i)).mono
    (gap_nonneg _ _ _ _) (by norm_num) (by norm_num)

theorem hess_pair (h : tile X t) (h' : tile Y s) (i j : Bool) :
    Tight (gap X t Y s) 151 200000 (hess b i j X t) (hess b' i j Y s) :=
  ((Tight.equal (prod (tau_size i) (tau_size j))).mul (curve_pair h h' i j)).mono
    (gap_nonneg _ _ _ _) (by norm_num) (by norm_num)

private theorem toVal {g : FN} {C E : ℝ}
    (hf : ∀ b b' X t Y s, tile X t → tile Y s → Tight (gap X t Y s) C E (g b X t) (g b' Y s))
    (hc : C ≤ 10^120) (he : E ≤ 10^120) : Val g (10^120) := by
  refine ⟨by positivity,fun b X t h => (hf b b X t X t h h).left.trans hc,?_⟩
  intro b b' X t Y s h h'
  exact (hf b b' X t Y s h h').close.trans
    (mul_le_mul he (gap_le _ _ _ _) (gap_nonneg _ _ _ _) (by positivity))

theorem val_grad (i : Bool) : Val (fun b => D i (B b)) (10^120) := by
  apply toVal (C:=10^24) (E:=10^26) _ (by norm_num) (by norm_num)
  intro b b' X t Y s h h'
  rw [D_B_tile h,D_B_tile h']
  exact grad_pair h h' i

theorem val_hess (i j : Bool) : Val (fun b => D j (D i (B b))) (10^120) := by
  apply toVal (C:=151) (E:=200000) _ (by norm_num) (by norm_num)
  intro b b' X t Y s h h'
  rw [DD_B_tile h,DD_B_tile h']
  exact hess_pair h h' i j

theorem ctrl (i : Bool) : Ctrl (fun b => D i (B b)) (10^120) :=
  ⟨fun _ _ _ h => D_smooth h,val_grad i,val_hess i true,val_hess i false⟩

theorem ctrl1 : Ctrl (fun b => d1 (B b)) (10^120) := ctrl true
theorem ctrl2 : Ctrl (fun b => d2 (B b)) (10^120) := ctrl false

#print axioms ctrl0
#print axioms ctrl1
#print axioms ctrl2
end
end Mid75.Energy
