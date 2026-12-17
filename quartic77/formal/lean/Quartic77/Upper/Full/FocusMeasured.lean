import Quartic77.Upper.Full.FocusCurl
import Quartic77.Upper.Axes

/-! The multiplied differential along the loop in principal axes. -/
namespace Whole77.Focus
open Quartic77.Fixed Function Quartic75.Dynamics
open Quartic77.Upper (Loop ChartLoop)
noncomputable section
set_option autoImplicit false

namespace Fn
variable (E : ℝ)
private theorem contxx : Continuous (uncurry (xx E)) := by
  unfold uncurry xx
  exact ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
private theorem contyy : Continuous (uncurry (yy E)) := by
  unfold uncurry yy
  exact (((continuous_const.neg).mul continuous_fst).add (continuous_const.mul continuous_snd))
private theorem contll : Continuous (uncurry (ll E)) := by
  unfold uncurry ll
  exact ((contyy E).add continuous_const)
private theorem contzz : Continuous (uncurry (zz E)) := by
  unfold uncurry zz
  exact ((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2))
private theorem contkk : Continuous (uncurry (kk E)) := by
  unfold uncurry kk
  exact ((continuous_const.sub (continuous_const.mul (continuous_fst.pow 2))).sub (continuous_const.mul (continuous_snd.pow 2)))
private theorem contrs : Continuous (uncurry (rs E)) := by
  unfold uncurry rs
  exact ((contkk E).add (continuous_const.mul ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
private theorem contsg : Continuous (uncurry (sg E)) := by
  unfold uncurry sg
  exact (continuous_const.mul continuous_const)
private theorem contS : Continuous (uncurry (S E)) := by
  unfold uncurry S
  exact ((contzz E).mul (contrs E))
theorem contD : Continuous (uncurry (D E)) := by
  unfold uncurry D
  exact ((contll E).mul (contS E))
private theorem contzu : Continuous (uncurry (zu E)) := by
  unfold uncurry zu
  exact ((continuous_const.neg).mul continuous_fst)
private theorem contzw : Continuous (uncurry (zw E)) := by
  unfold uncurry zw
  exact ((continuous_const.neg).mul continuous_snd)
private theorem contru : Continuous (uncurry (ru E)) := by
  unfold uncurry ru
  exact ((((continuous_const.neg).mul continuous_const).mul continuous_fst).add (continuous_const.mul continuous_const))
private theorem contrw1 : Continuous (uncurry (rw1 E)) := by
  unfold uncurry rw1
  exact ((((continuous_const.neg).mul continuous_const).mul continuous_snd).add (continuous_const.mul continuous_const))
private theorem contomU : Continuous (uncurry (omU E)) := by
  unfold uncurry omU
  exact (((((contzz E).mul ((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst))).mul continuous_fst).sub ((continuous_const.add (continuous_const.mul (contzz E))).add (continuous_const.mul ((contzz E).pow 2)))).add (((continuous_const.mul continuous_const).mul continuous_const).mul continuous_fst))
private theorem contomW : Continuous (uncurry (omW E)) := by
  unfold uncurry omW
  exact (((((contzz E).mul ((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst))).mul continuous_snd).add ((continuous_const.add (continuous_const.mul (contzz E))).add (continuous_const.mul ((contzz E).pow 2)))).add (((continuous_const.mul continuous_const).mul continuous_const).mul continuous_snd))
private theorem contT : Continuous (uncurry (T E)) := by
  unfold uncurry T
  exact (((continuous_const.add (continuous_const.mul (contxx E))).add ((continuous_const.mul ((contxx E).pow 2)).mul (contxx E))).add ((continuous_const.mul (((contxx E).pow 2).pow 2)).mul (contxx E)))
private theorem contb : Continuous (uncurry (b E)) := by
  unfold uncurry b
  exact ((continuous_const.neg).mul (((contxx E).pow 2).pow 2))
private theorem conthu : Continuous (uncurry (hu E)) := by
  unfold uncurry hu
  exact ((contomU E).add (continuous_const.mul ((continuous_snd.mul ((continuous_const.add (continuous_const.mul (contzz E))).add (continuous_const.mul (contkk E)))).add (continuous_const.mul (contb E)))))
private theorem conthw : Continuous (uncurry (hw E)) := by
  unfold uncurry hw
  exact ((contomW E).add (continuous_const.mul ((continuous_fst.mul ((continuous_const.add (continuous_const.mul (contzz E))).add (continuous_const.mul (contkk E)))).add (continuous_const.mul (contb E)))))
private theorem contRU : Continuous (uncurry (RU E)) := by
  unfold uncurry RU
  exact ((((contrs E).mul (contzu E)).add ((continuous_const.mul (contzz E)).mul (contru E))).sub ((contsg E).mul (conthu E)))
private theorem contRW : Continuous (uncurry (RW E)) := by
  unfold uncurry RW
  exact ((((contrs E).mul (contzw E)).add ((continuous_const.mul (contzz E)).mul (contrw1 E))).sub ((contsg E).mul (conthw E)))
theorem contNU : Continuous (uncurry (NU E)) := by
  unfold uncurry NU
  exact (((contll E).mul (contRU E)).sub ((continuous_const.mul ((contS E).sub ((contsg E).mul (contT E)))).mul continuous_const))
private theorem contNW : Continuous (uncurry (NW E)) := by
  unfold uncurry NW
  exact (((contll E).mul (contRW E)).add ((continuous_const.mul ((contS E).sub ((contsg E).mul (contT E)))).mul continuous_const))
private theorem contP : Continuous (uncurry (P E)) := by
  unfold uncurry P
  exact (((((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).add ((continuous_const.mul (continuous_fst.pow 2)).mul continuous_fst)).add ((continuous_const.mul (continuous_fst.pow 2)).mul continuous_snd)).add ((continuous_const.mul continuous_fst).mul (continuous_snd.pow 2))).add ((continuous_const.mul (continuous_snd.pow 2)).mul continuous_snd))
private theorem contB : Continuous (uncurry (B E)) := by
  unfold uncurry B
  exact (continuous_const.add ((contsg E).mul (contP E)))
theorem contA : Continuous (uncurry (A E)) := by
  unfold uncurry A
  exact ((contB E).mul (contNU E))
theorem contL3 : Continuous (uncurry (L3 E)) := by
  unfold uncurry L3
  exact (((contll E).pow 2).mul (contll E))
theorem contJN : Continuous (uncurry (JN E)) := by
  unfold uncurry JN
  exact ((contB E).mul (contNW E))
private theorem contPW : Continuous (uncurry (PW E)) := by
  unfold uncurry PW
  exact ((((continuous_const.add (continuous_const.mul (continuous_const.mul continuous_snd))).add (continuous_const.mul (continuous_fst.pow 2))).add ((continuous_const.mul continuous_fst).mul (continuous_const.mul continuous_snd))).add (((continuous_const.mul (continuous_const.mul continuous_snd)).mul continuous_snd).add (continuous_const.mul (continuous_snd.pow 2))))
private theorem contBW : Continuous (uncurry (BW E)) := by
  unfold uncurry BW
  exact ((contsg E).mul (contPW E))
private theorem contyyW : Continuous (uncurry (yyW E)) := by
  unfold uncurry yyW
  exact continuous_const
private theorem contllW : Continuous (uncurry (llW E)) := by
  unfold uncurry llW
  exact (contyyW E)
private theorem contkkW : Continuous (uncurry (kkW E)) := by
  unfold uncurry kkW
  exact ((continuous_const.mul (continuous_const.mul continuous_snd)).neg)
private theorem contrsW : Continuous (uncurry (rsW E)) := by
  unfold uncurry rsW
  exact ((contkkW E).add (continuous_const.mul continuous_const))
private theorem contzzW : Continuous (uncurry (zzW E)) := by
  unfold uncurry zzW
  exact ((continuous_const.mul continuous_snd).neg)
private theorem contomUW : Continuous (uncurry (omUW E)) := by
  unfold uncurry omUW
  exact (((((contzzW E).mul ((continuous_const.mul continuous_snd).sub (continuous_const.mul continuous_fst))).add ((contzz E).mul continuous_const)).mul continuous_fst).sub ((continuous_const.mul (contzzW E)).add (continuous_const.mul ((continuous_const.mul (contzz E)).mul (contzzW E)))))
private theorem contxxW : Continuous (uncurry (xxW E)) := by
  unfold uncurry xxW
  exact continuous_const
private theorem contbW : Continuous (uncurry (bW E)) := by
  unfold uncurry bW
  exact ((continuous_const.neg).mul ((continuous_const.mul ((contxx E).pow 2)).mul ((continuous_const.mul (contxx E)).mul (contxxW E))))
private theorem conthuW : Continuous (uncurry (huW E)) := by
  unfold uncurry huW
  exact ((contomUW E).add (continuous_const.mul ((((continuous_const.add (continuous_const.mul (contzz E))).add (continuous_const.mul (contkk E))).add (continuous_snd.mul ((continuous_const.mul (contzzW E)).add (continuous_const.mul (contkkW E))))).add (continuous_const.mul (contbW E)))))
private theorem contRUW : Continuous (uncurry (RUW E)) := by
  unfold uncurry RUW
  exact ((((contrsW E).mul (contzu E)).add ((continuous_const.mul (contzzW E)).mul (contru E))).sub ((contsg E).mul (conthuW E)))
private theorem contSW : Continuous (uncurry (SW E)) := by
  unfold uncurry SW
  exact (((contzzW E).mul (contrs E)).add ((contzz E).mul (contrsW E)))
private theorem contTW : Continuous (uncurry (TW E)) := by
  unfold uncurry TW
  exact (((continuous_const.mul (contxxW E)).add (((continuous_const.mul ((continuous_const.mul (contxx E)).mul (contxxW E))).mul (contxx E)).add ((continuous_const.mul ((contxx E).pow 2)).mul (contxxW E)))).add (((continuous_const.mul ((continuous_const.mul ((contxx E).pow 2)).mul ((continuous_const.mul (contxx E)).mul (contxxW E)))).mul (contxx E)).add ((continuous_const.mul (((contxx E).pow 2).pow 2)).mul (contxxW E))))
private theorem contNUW : Continuous (uncurry (NUW E)) := by
  unfold uncurry NUW
  exact ((((contllW E).mul (contRU E)).add ((contll E).mul (contRUW E))).sub ((continuous_const.mul ((contSW E).sub ((contsg E).mul (contTW E)))).mul continuous_const))
theorem contAW : Continuous (uncurry (AW E)) := by
  unfold uncurry AW
  exact (((contBW E).mul (contNU E)).add ((contB E).mul (contNUW E)))
theorem contDW : Continuous (uncurry (DW E)) := by
  unfold uncurry DW
  exact (((contllW E).mul (contS E)).add ((contll E).mul (contSW E)))

end Fn

def A (u w : ℝ) := Fn.A eps u w/Fn.D eps u w
def B (u w : ℝ) := Fn.JN eps u w/Fn.D eps u w
def ay (u w : ℝ) := (Fn.AW eps u w*Fn.D eps u w-Fn.A eps u w*Fn.DW eps u w)/(Fn.D eps u w)^2
def bx (u w : ℝ) := (Fn.JNU eps u w*Fn.D eps u w-Fn.JN eps u w*Fn.DU eps u w)/(Fn.D eps u w)^2
def v (u w : ℝ) := Fn.NU eps u w/Fn.L3 eps u w

variable {Γ : Set Plane} (l : ChartLoop Γ)
def axes : Loop := l.toLoop.coord c (-e) (by rw [neg_sq];exact rot)
theorem axes_u (t : ℝ) : ((axes l).z t).1 = Aux.U (l.x t) (l.y t) := by
  change c*l.x t+ -e*l.y t=c*l.x t-e*l.y t
  ring
theorem axes_w (t : ℝ) : ((axes l).z t).2 = Aux.W (l.x t) (l.y t) := by
  change - -e*l.x t+c*l.y t=e*l.x t+c*l.y t
  ring

theorem measured (t : ℝ) :
    ((axes l).V t).2=v ((axes l).z t).1 ((axes l).z t).2 ∧
    A ((axes l).z t).1 ((axes l).z t).2*((axes l).V t).1+
    B ((axes l).z t).1 ((axes l).z t).2*((axes l).V t).2=0 := by
  let u := ((axes l).z t).1
  let w := ((axes l).z t).2
  have hx : Fn.xx eps u w=l.x t := by
    unfold u w
    rw [axes_u,axes_w]
    unfold Fn.xx Aux.U Aux.W
    linear_combination (l.x t)*rot
  have hy : Fn.yy eps u w=l.y t := by
    unfold u w
    rw [axes_u,axes_w]
    unfold Fn.yy Aux.U Aux.W
    linear_combination (l.y t)*rot
  have he : Fn.ll eps u w=Aux.L (l.y t) := by rw [Fn.ll,hy];rfl
  have hn : Fn.ll eps u w ≠ 0 := he.symm ▸ l.off t
  have hu := Fn.pull u w 1 0 hn
  have hw := Fn.pull u w 0 1 hn
  simp only [hx,hy,he,mul_one,mul_zero,zero_add,add_zero,Aux.alpha_linear] at hu hw
  have hV : ((axes l).V t).1= -Fn.NW eps u w /Fn.L3 eps u w ∧
      ((axes l).V t).2=Fn.NU eps u w/Fn.L3 eps u w := by
    change c*(l.V t).1 + -e*(l.V t).2 = _ ∧ - -e*(l.V t).1+c*(l.V t).2=_
    rw [l.speed,Fn.L3,←hw,←hu,he]
    change c*(1/(Aux.L (l.y t))^2*(-Aux.alphaY (l.x t) (l.y t))) +
      -e*(1/(Aux.L (l.y t))^2*Aux.alphaX (l.x t) (l.y t)) = _ ∧
      - -e*(1/(Aux.L (l.y t))^2*(-Aux.alphaY (l.x t) (l.y t)))+
      c*(1/(Aux.L (l.y t))^2*Aux.alphaX (l.x t) (l.y t))=_
    have hl : Aux.L (l.y t)≠0 := l.off t
    constructor <;> field_simp <;> ring
  refine ⟨hV.2,?_⟩
  change A u w*((axes l).V t).1+B u w*((axes l).V t).2=0
  rw [hV.1,hV.2,A,B,Fn.A,Fn.JN]
  ring

end
end Whole77.Focus
