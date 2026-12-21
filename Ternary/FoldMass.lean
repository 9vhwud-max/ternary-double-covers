import Ternary.FoldLight
import Ternary.SpanTightGrid

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open scoped Classical
set_option maxHeartbeats 6000000

theorem size243 : census 1 1 (fun y : Window 6 => if Flat y then 1 else 0) = 243 := by
  let g (i : Fin 6) := if i=0 then 0 else 1
  have e (y : Window 6) :
      (if Flat y then 1 else 0) = SpanT.grid g (fun _ => none) y := by
    have eq : Flat y ↔ SpanT.area g (fun _ => none) y := by
      constructor
      · intro q k
        cases k using Fin.cases with
        | zero => simpa [g] using q.1
        | succ j => simpa [g,Fin.succ_ne_zero] using q.2 j
      intro q
      exact ⟨by simpa [g] using q 0,fun j => by simpa [g,Fin.succ_ne_zero] using q j.succ⟩
    simp [SpanT.grid,eq]
  rw [funext e,SpanT.volume _ _ (fun i => by unfold g;split <;> decide)]
  rw [show sumI g = 5 by unfold g;decide +kernel]

/-- Split the computation to bound kernel memory. -/
private theorem sky : census 1 1 (fun w : Window 4 => N (none,w) - 4) = 204 := by
  decide +kernel

private theorem zero : census 1 1 (fun w : Window 4 => N (some 0,w) - 4) = 4 := by
  decide +kernel

private theorem one : census 1 1 (fun w : Window 4 => N (some 1,w) - 4) = 42 := by
  decide +kernel

private theorem two : census 1 1 (fun w : Window 4 => N (some 2,w) - 4) = 42 := by
  decide +kernel

private theorem tally292 : census 1 1 (fun w : Window 5 => N w - 4) = 292 := by
  rw [census]
  simp only [Nat.one_mul,census_add,sky,zero,one,two]

theorem mass292 :
    census 1 1 (fun y : Window 6 => if axis y 0 = none then residue L y else 0) = 292 := by
  have r (w : Window 5) : residue L (none,w) = N w - 4 := by
    change count L (at5 w) - 2 - 2 = _
    rw [sync];omega
  rw [census]
  change census 1 1 (fun w : Window 5 => 1 * residue L (none,w) + 1 * (0+0+0)) = _
  simpa only [r,Nat.one_mul,Nat.add_zero] using tally292

end Ternary.FoldEx
