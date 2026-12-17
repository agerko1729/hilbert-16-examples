import Quartic77.Macro.ArcNumbers

/-! # Combining independent calculations on successive subintervals -/
namespace Low77.Packed.Data
set_option autoImplicit false

structure Job where
  tree : Tree
  lo : Model
  hi : Model

def Sample.job (a : Sample) (v : Bool) : Job := ⟨a.tree,(a.inputs v).start,(a.inputs v).stop⟩
/-- A partition can be chosen independently for the period and its slope. -/
def Sample.done (a : Sample) (v : Bool) : Prop :=
  ∃ p : Tree, score (result p w (a.inputs v) v) (a.value v) (tol v)

def Sample.task (a : Sample) (v : Bool) (p : Tree) : Job :=
  ⟨p,(a.inputs v).start,(a.inputs v).stop⟩

def Job.next (b : Job) (i : Bool) : Job :=
  match b.tree with
  | .leaf => b
  | .split l r =>
    let m := mid b.lo b.hi
    if i then ⟨r,m,b.hi⟩ else ⟨l,b.lo,m⟩

def Job.branches (j : Job) := match j.tree with | .leaf => false | .split .. => true
def Job.run (b : Job) (a : Sample) (v : Bool) :=
  b.tree.check (arc w (a.inputs v).params v) b.lo b.hi

theorem Job.joined {b : Job} (a : Sample) (v : Bool) (h : b.branches = true) :
    b.run a v = ((b.next false).run a v).add ((b.next true).run a v) := by
  cases b with
  | mk t l r =>
    cases t with
    | leaf => contradiction
    | split _ _ => rfl

theorem Job.fit {b : Job} {a : Sample} {v : Bool} {x y e f z u : ℤ}
    (h : b.branches = true)
    (hl : score ((b.next false).run a v) x e)
    (hr : score ((b.next true).run a v) y f)
    (hv : |x+y-z| + e + f ≤ u) :
    score (b.run a v) z u := by
  rw [Job.joined a v h]
  unfold score Box.add
  unfold score at hl hr
  let L := (b.next false).run a v
  let R := (b.next true).run a v
  have hb : |L.value + R.value - z| ≤ |L.value-x| + |R.value-y| + |x+y-z| := by
    rw [show L.value+R.value-z = (L.value-x + (R.value-y)) + (x+y-z) by ring]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  dsimp only [L,R] at hb
  linarith only [hb,hl,hr,hv]

end Low77.Packed.Data
