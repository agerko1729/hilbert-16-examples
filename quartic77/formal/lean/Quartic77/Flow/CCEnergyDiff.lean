import Quartic77.Flow.CCTile

/-! # Smoothness and derivatives of the deficit on both central tiles -/
namespace Cap77.Energy
open Cap75 (d1 d2)
noncomputable section
def line (i : Bool) (X t s : ℝ) := (if i then s else X, if i then t else s)
def start (i : Bool) (X t : ℝ) := if i then X else t
def run (i : Bool) (X t : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ) :=
  g (line i X t s).1 (line i X t s).2
def D (i : Bool) := if i then d1 else d2

variable {b i j : Bool} {X t : ℝ}

theorem run_start (g : ℝ → ℝ → ℝ) : run i X t g (start i X t) = g X t := by
  cases i <;> rfl

theorem D_eq (g : ℝ → ℝ → ℝ) : D i g X t = deriv (run i X t g) (start i X t) := by
  cases i <;> rfl

end
end Cap77.Energy

namespace Center77.Energy
noncomputable section
open Quartic77.Fixed Filter Center77.Geom
open Cap77.Geom (vi vj)
open Cap77.Energy (line run start run_start)
open scoped Topology

abbrev D := Cap77.Energy.D

def tau (j i : Bool) : ℝ := if i then 1 else sgn j

def grad (j b i : Bool) (X t : ℝ) :=
  -(tau j i) * (Zi j i X t / Z j X t + (Data.nu:ℝ) * (Li j b i X t / L j b X t))

def raw (j b : Bool) (X t : ℝ) :=
  (Chart.T-(Real.log (Z j X t) + Real.log (L j b X t) / Chart.m))

variable {i b j : Bool} {X t : ℝ}

theorem B0 (j : Bool) : B j false 0 0 = 0 := by
  have h : F j false 0 0 = Chart.T := by
    rw [(unclip (tile_zero j)).2.2]
    simp only [point,mul_zero,add_zero]
    exact Quartic77.Fixed.Dyadic.Contact.xi_height
  rw [B,h,sub_self]

theorem continuous (j b : Bool) : Continuous (Function.uncurry (B j b)) := by
  have z : Continuous (fun p : ℝ × ℝ => max (1/1000) (Z j p.1 p.2)) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have l : Continuous (fun p : ℝ × ℝ => max (1/G^2) (L j b p.1 p.2)) := by
    unfold L u w point Cap77.Geom.sl Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  have hz (p : ℝ × ℝ) : max (1/1000) (Z j p.1 p.2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hl (p : ℝ × ℝ) : max (1/G^2) (L j b p.1 p.2) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (one_div_pos.mpr (pow_pos G_pos 2)) (le_max_left _ _))
  exact continuous_const.sub ((z.log hz).add ((l.log hl).div_const Chart.m))

private theorem active (hz : 1/1000 < Z j X t) (hl : 1/G^2 < L j b X t) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (X,t), 1/1000 < Z j p.1 p.2 ∧ 1/G^2 < L j b p.1 p.2 := by
  have q : ContinuousAt (fun p : ℝ × ℝ => Z j p.1 p.2) (X,t) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have k : ContinuousAt (fun p : ℝ × ℝ => L j b p.1 p.2) (X,t) := by
    unfold L u w point Cap77.Geom.sl Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  exact (q.eventually (lt_mem_nhds hz)).and (k.eventually (lt_mem_nhds hl))

theorem unclipped (hz : 1/1000 < Z j X t) (hl : 1/G^2 < L j b X t) :
    Function.uncurry (B j b) =ᶠ[𝓝 (X,t)] Function.uncurry (raw j b) := by
  filter_upwards [active hz hl] with p hp
  change B j b p.1 p.2 = raw j b p.1 p.2
  rw [B,F_formula,max_eq_right hp.1.le,max_eq_right hp.2.le,raw]

theorem smooth (h : tile j X t) : ContDiffAt ℝ 2 (Function.uncurry (B j b)) (X,t) := by
  have hz := (Zpos h).ne'
  have hl := (Lpos (b:=b) h).ne'
  have hs : ContDiffAt ℝ 2 (Function.uncurry (raw j b)) (X,t) := by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => raw j b p.1 p.2) (X,t)
    unfold raw Z L Cap77.Geom.sl u w point Aux.Q Aux.K Aux.shift Aux.U Aux.W
    fun_prop (disch := assumption)
  exact hs.congr_of_eventuallyEq (unclipped (inside (b:=b) h).1 (inside (b:=b) h).2)

private theorem du : HasDerivAt (run i X t (u j)) (tau j i*vi i) (start i X t) := by
  have h : run i X t (u j) = fun s => u j X t + tau j i*vi i*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,u,point,Aux.U,start,tau,vi,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul (tau j i*vi i)).const_add (u j X t))

private theorem dw : HasDerivAt (run i X t (w j)) (tau j i*vj i) (start i X t) := by
  have h : run i X t (w j) = fun s => w j X t + tau j i*vj i*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,w,point,Aux.W,start,tau,vj,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul (tau j i*vj i)).const_add (w j X t))

private theorem dZ : HasDerivAt (run i X t (Z j)) (tau j i * Zi j i X t) (start i X t) := by
  have h := Quartic77.Fixed.Dyadic.ChordForm.Q_deriv (du (j:=j) (i:=i) (X:=X) (t:=t)) (dw (j:=j) (i:=i) (X:=X) (t:=t))
  rw [run_start,run_start] at h
  convert h using 1
  unfold Zi Cap77.Geom.zi Aux.dQ
  ring

private theorem dL : HasDerivAt (run i X t (L j b)) (tau j i * Li j b i X t) (start i X t) := by
  have hu := du (j:=j) (i:=i) (X:=X) (t:=t)
  have hw := dw (j:=j) (i:=i) (X:=X) (t:=t)
  have h := Quartic77.Fixed.Dyadic.ChordForm.K_deriv hu hw
  rw [run_start,run_start] at h
  convert h.add (((hu.const_mul (Data.uU:ℝ)).add (hw.const_mul (Data.uW:ℝ))).const_mul (ep b)) using 1
  unfold Li Cap77.Geom.li Aux.dK Aux.shift
  ring

theorem D_B (hz : 1/1000 < Z j X t) (hl : 1/G^2 < L j b X t) :
    D i (B j b) X t = grad j b i X t := by
  have hq := (dZ (j:=j) (i:=i) (X:=X) (t:=t)).log (by rw [run_start]; linarith only [hz])
  have hk := (dL (b:=b) (j:=j) (i:=i) (X:=X) (t:=t)).log (by
    rw [run_start]
    exact ((one_div_pos.mpr (pow_pos G_pos 2)).trans hl).ne')
  have hd := (hasDerivAt_const (start i X t) Chart.T).sub (hq.add (hk.div_const Chart.m))
  rw [run_start,run_start] at hd
  have h : HasDerivAt (run i X t (raw j b)) (grad j b i X t) (start i X t) := by
    convert hd using 1
    rw [grad,Cap77.Geom.nu_eq]
    ring
  have he : run i X t (B j b) =ᶠ[𝓝 (start i X t)] run i X t (raw j b) := by
    have hc : Tendsto (line i X t) (𝓝 (start i X t)) (𝓝 (X,t)) := by
      cases i
      · exact (show ContinuousAt (fun s => (X,s)) t by fun_prop)
      · exact (show ContinuousAt (fun s => (s,t)) X by fun_prop)
    exact (unclipped hz hl).comp_tendsto hc
  rw [D,Cap77.Energy.D_eq]
  exact (h.congr_of_eventuallyEq he).deriv

theorem D_B_tile (h : tile j X t) : D i (B j b) X t = grad j b i X t :=
  D_B (inside (b:=b) h).1 (inside (b:=b) h).2

theorem D_B_near (h : tile j X t) :
    Function.uncurry (grad j b i) =ᶠ[𝓝 (X,t)] Function.uncurry (D i (B j b)) := by
  filter_upwards [active (inside (b:=b) h).1 (inside (b:=b) h).2] with p hp
  exact (D_B hp.1 hp.2).symm

end
end Center77.Energy
