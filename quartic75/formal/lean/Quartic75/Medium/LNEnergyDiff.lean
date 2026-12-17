import Quartic75.Medium.LNEnergyData

/-! # First and second derivatives of the height deficit in the cap chart -/
namespace Mid75.Energy
open Quartic75 Geom Filter
open scoped Topology
noncomputable section
local notation "nu" => (Data.nu:ℝ)

def tau (i : Bool) := if i then 1 else -a
def line (i : Bool) (X t s : ℝ) := (if i then s else X, if i then t else s)
def start (i : Bool) (X t : ℝ) := if i then X else t
def run (i : Bool) (X t : ℝ) (g : ℝ → ℝ → ℝ) (s : ℝ) :=
  g (line i X t s).1 (line i X t s).2
def D (i : Bool) := if i then d1 else d2

def S (i : Bool) (X t : ℝ) := Zi i X t / Z X t
def N (b i : Bool) (X t : ℝ) := Li b i X t / L b X t
def Fgrad (b i : Bool) (X t : ℝ) := S i X t + nu*N b i X t
def grad (b i : Bool) (X t : ℝ) := -(tau i/a)*Fgrad b i X t
def curvature (b i j : Bool) (X t : ℝ) :=
  S i X t*S j X t - zij i j/Z X t + nu*(N b i X t*N b j X t - lij i j/L b X t)
def hess (b i j : Bool) (X t : ℝ) := tau i*tau j*curvature b i j X t

variable {b i j : Bool} {X t : ℝ}

theorem run_start (g : ℝ → ℝ → ℝ) : run i X t g (start i X t) = g X t := by
  cases i <;> rfl

theorem D_eq (g : ℝ → ℝ → ℝ) : D i g X t = deriv (run i X t g) (start i X t) := by
  cases i <;> rfl

private theorem du : HasDerivAt (run i X t u) (a*tau i*vi i) (start i X t) := by
  have h : run i X t u = fun s => u X t + (a*tau i*vi i)*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,u,point,Aux.U,start,tau,vi,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul
    (a*tau i*vi i)).const_add (u X t))

private theorem dw : HasDerivAt (run i X t w) (a*tau i*vj i) (start i X t) := by
  have h : run i X t w = fun s => w X t + (a*tau i*vj i)*(s-start i X t) := by
    funext s
    cases i <;> simp only [run,line,w,point,Aux.W,start,tau,vj,if_true,
      Bool.false_eq_true,if_false] <;> ring
  rw [h]
  simpa only [mul_one] using
    ((((hasDerivAt_id' (start i X t)).sub_const (start i X t)).const_mul
    (a*tau i*vj i)).const_add (w X t))

private theorem dZ : HasDerivAt (run i X t Z) (a*tau i*Zi i X t) (start i X t) := by
  have h := Dyadic.ChordForm.Q_deriv (du (i:=i) (X:=X) (t:=t)) (dw (i:=i) (X:=X) (t:=t))
  rw [run_start,run_start] at h
  convert h using 1
  unfold Zi zi Aux.dQ
  ring

private theorem dL : HasDerivAt (run i X t (L b)) (a*tau i*Li b i X t) (start i X t) := by
  have hu := du (i:=i) (X:=X) (t:=t)
  have hw := dw (i:=i) (X:=X) (t:=t)
  have h := Dyadic.ChordForm.K_deriv hu hw
  rw [run_start,run_start] at h
  convert h.add (((hu.const_mul (Data.uU:ℝ)).add (hw.const_mul (Data.uW:ℝ))).const_mul (ep b)) using 1
  unfold Li li Aux.dK Aux.shift
  ring

private theorem dZi : HasDerivAt (run j X t (Zi i)) (a*tau j*zij i j) (start j X t) := by
  have hu := du (i:=j) (X:=X) (t:=t)
  have hw := dw (i:=j) (X:=X) (t:=t)
  convert ((hu.mul_const (vi i)).add (hw.mul_const (vj i))).const_mul (-2) using 1
  unfold zij zi Aux.dQ
  ring

private theorem dLi : HasDerivAt (run j X t (Li b i)) (a*tau j*lij i j) (start j X t) := by
  have hu := du (i:=j) (X:=X) (t:=t)
  have hw := dw (i:=j) (X:=X) (t:=t)
  have h := (((hu.const_mul (Data.p:ℝ)).mul_const (vi i)).add
    ((hw.const_mul (Data.q:ℝ)).mul_const (vj i))).const_mul (-2)
  convert h.add_const (ep b * Aux.shift (vi i) (vj i)) using 1
  unfold lij Aux.dK
  ring

theorem partial_B (hz : Z X t ≠ 0) (hl : L b X t ≠ 0) :
    HasDerivAt (run i X t (B b)) (grad b i X t) (start i X t) := by
  have hq := (dZ (i:=i) (X:=X) (t:=t)).log (by rw [run_start]; exact hz)
  have hk := (dL (b:=b) (i:=i) (X:=X) (t:=t)).log (by rw [run_start]; exact hl)
  have hd := ((hasDerivAt_const (start i X t) Chart.T).sub
    (hq.add (hk.const_mul nu))).div_const (a^2)
  rw [run_start,run_start] at hd
  convert hd using 1
  · funext s
    exact B_eq _ _ _
  · unfold grad Fgrad S N
    field_simp [a_pos.ne']
    ring

theorem D_B (hz : Z X t ≠ 0) (hl : L b X t ≠ 0) : D i (B b) X t = grad b i X t := by
  rw [D_eq]
  exact (partial_B hz hl).deriv

theorem D_B_tile (h : tile X t) : D i (B b) X t = grad b i X t :=
  D_B (Zpos h).ne' (Lpos h).ne'

theorem partial_grad (hz : Z X t ≠ 0) (hl : L b X t ≠ 0) :
    HasDerivAt (run j X t (grad b i)) (hess b i j X t) (start j X t) := by
  have hq := (dZi (i:=i) (j:=j) (X:=X) (t:=t)).div dZ (by rw [run_start]; exact hz)
  have hk := (dLi (b:=b) (i:=i) (j:=j) (X:=X) (t:=t)).div (dL (b:=b)) (by rw [run_start]; exact hl)
  have hd := (hq.add (hk.const_mul nu)).const_mul (-(tau i/a))
  simp only [run_start] at hd
  convert hd using 1
  unfold hess curvature S N
  field_simp [a_pos.ne']
  ring

theorem partial_D (hz : Z X t ≠ 0) (hl : L b X t ≠ 0) :
    HasDerivAt (run j X t (D i (B b))) (hess b i j X t) (start j X t) := by
  apply (partial_grad (i:=i) (j:=j) hz hl).congr_of_eventuallyEq
  have hq := (dZ (i:=j) (X:=X) (t:=t)).continuousAt.eventually_ne
    (by rw [run_start]; exact hz)
  have hk := (dL (b:=b) (i:=j) (X:=X) (t:=t)).continuousAt.eventually_ne
    (by rw [run_start]; exact hl)
  filter_upwards [hq,hk] with s hs ht
  exact D_B hs ht

theorem DD_B_tile (h : tile X t) : D j (D i (B b)) X t = hess b i j X t := by
  rw [D_eq]
  exact (partial_D (Zpos h).ne' (Lpos h).ne').deriv

theorem smooth (h : tile X t) : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => B b p.1 p.2) (X,t) := by
  have hz := (Zpos h).ne'
  have hl := (Lpos (b:=b) h).ne'
  simp only [B_eq]
  unfold Z L sl u w point Aux.Q Aux.K Aux.shift Aux.U Aux.W
  fun_prop (disch := assumption)

theorem D_smooth (h : tile X t) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => D i (B b) p.1 p.2) (X,t) := by
  have hz := (Zpos h).ne'
  have hl := (Lpos (b:=b) h).ne'
  have ha : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => grad b i p.1 p.2) (X,t) := by
    unfold grad Fgrad S N Zi Li zi li Z L sl u w point Aux.Q Aux.K Aux.shift Aux.U Aux.W Aux.dQ Aux.dK
    fun_prop (disch := assumption)
  apply ha.congr_of_eventuallyEq
  have q : ContinuousAt (fun p : ℝ × ℝ => Z p.1 p.2) (X,t) := by
    unfold Z u w point Aux.Q Aux.U Aux.W
    fun_prop
  have k : ContinuousAt (fun p : ℝ × ℝ => L b p.1 p.2) (X,t) := by
    unfold L sl u w point Aux.K Aux.shift Aux.U Aux.W
    fun_prop
  filter_upwards [q.eventually_ne hz,k.eventually_ne hl] with p hq hk
  exact D_B hq hk

end
end Mid75.Energy
