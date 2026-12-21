import Ternary.PrismJoint
import Ternary.RealMixedIsland

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

/-- The visible list is prescribed only as a multiset.  No condition is
imposed on its prefix colours, multiplicity order or invisible boxes. -/
def Visible (L : List (Box 6)) := (oddSlice L 0 none).Perm Mixed.B

variable {L : List (Box 6)}

theorem Visible.tail (v : Visible L) (w : Window 5) (j : Fin 5) :
    field L j.succ (none,w) % 2 = field Mixed.B j w % 2 := by
  rw [Prism.prefixField,field,Prism.reorder v];rfl

theorem Visible.marks (v : Visible L) (w : Window 5) :
    count L (none,w) = count Mixed.B w := by
  change count L (extendAt w 0 none) = _
  rw [←oddSlice_count,count,Prism.reorder v]
  rfl

theorem Visible.flip (v : Visible L) (h : Double L) (w : Window 5) :
    field L 0 (none,w) % 2 = 1 ↔ total Mixed.B (vol w) % 4 = 0 := by
  have t := double_mod h (none,w)
  rw [←Prism.prefixVolume,Prism.reorder v] at t;omega

private def pick (i j : Fin 5) : Window 5 × Cut :=
  match i.val, j.val with
  | 0,1 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 0,2 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 0,3 => ((some 0,some 0,some 0,some 0,some 1,()),some 2)
  | 0,4 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 1,0 => ((some 0,some 0,some 0,some 1,some 0,()),some 1)
  | 1,2 => ((some 0,some 0,some 0,some 1,some 0,()),some 2)
  | 1,3 => ((some 0,some 0,some 0,some 1,some 0,()),some 1)
  | 1,4 => ((some 0,some 0,some 0,some 1,some 0,()),some 2)
  | 2,0 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 2,1 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 2,3 => ((some 0,some 0,some 0,some 0,some 1,()),some 2)
  | 2,4 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 3,0 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 3,1 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 3,2 => ((some 0,some 0,some 0,some 0,some 1,()),some 2)
  | 3,4 => ((some 0,some 0,some 0,some 0,some 1,()),some 1)
  | 4,0 => ((some 0,some 0,some 0,some 1,some 0,()),some 1)
  | 4,1 => ((some 0,some 0,some 0,some 1,some 0,()),some 2)
  | 4,2 => ((some 0,some 0,some 0,some 1,some 0,()),some 2)
  | 4,3 => ((some 0,some 0,some 0,some 1,some 0,()),some 1)
  | _,_ => ((none,none,none,none,none,()),none)

private theorem certified : ∀ i j : Fin 5, i ≠ j →
    field Mixed.B i (pick i j).1 % 2 = 1 ∧
    field Mixed.B j (put (pick i j).1 i (pick i j).2) % 2 ≠ field Mixed.B j (pick i j).1 % 2 := by
  decide +kernel

theorem arrows (v : Visible L) (i j : Fin 5) (ne : i ≠ j) :
    changes L i.succ j.succ := by
  obtain ⟨a,b⟩ := certified i j ne
  refine ⟨(none,(pick i j).1),(pick i j).2,(v.tail _ i).trans a,?_⟩
  change field L j.succ (none,put (pick i j).1 i (pick i j).2) % 2 ≠ _
  rw [v.tail,v.tail];exact b

theorem escape (v : Visible L) (h : Double L) : changes L (4 : Fin 5).succ 0 := by
  let a : Window 5 := (some 0,some 1,some 0,some 1,some 2,())
  let b : Window 5 := (some 0,some 1,some 0,some 1,some 0,())
  refine ⟨(none,a),some 0,(v.tail a 4).trans (by decide +kernel),?_⟩
  change field L 0 (none,b) % 2 ≠ field L 0 (none,a) % 2
  have p : field L 0 (none,a) % 2 = 1 := (v.flip h a).mpr (by decide +kernel)
  rw [p];exact mt (v.flip h b).mp (by decide +kernel)

/-- Any return arrow places all six axes in a single component. -/
theorem terminal (v : Visible L) (h : Double L) (w : Five L) (j : Fin 5) :
    ¬ changes L 0 j.succ := by
  intro e
  have to (k : Fin 5) : Path L 0 k.succ := by
    have a : Path L 0 j.succ := .step (.nil _) e
    by_cases b : j=k
    · subst j;exact a
    exact .step a (arrows v _ _ b)
  have back (k : Fin 5) : Path L k.succ 0 := by
    have a : Path L k.succ (4 : Fin 5).succ := by
      by_cases b : k=4
      · subst k;exact .nil _
      exact .step (.nil _) (arrows v _ _ b)
    exact .step a (escape v h)
  have f : component L 0 = fun _ => 1 := by
    funext k;cases k using Fin.cases with
    | zero => simp [component,Path.nil]
    | succ k => simp [component,to k,back k]
  have t := w 0
  rw [f] at t
  exact (by decide : ¬(6:Nat) ≤ 5) t

end Ternary.Surge
