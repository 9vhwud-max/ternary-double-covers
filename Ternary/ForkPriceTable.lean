import Ternary.ForkPriceRows

namespace Ternary.Active.Refine.Cascade.Crossing.Test
open Chart Lower Foot.Mixed

def point : Fin 5 → Window 5
  | 0 => (none,some 0,some 0,some 0,some 1,())
  | 1 => (some 0,none,some 0,some 1,some 0,())
  | 2 => (some 0,some 0,none,some 0,some 1,())
  | 3 => (some 0,some 0,some 0,none,some 1,())
  | _ => (some 0,some 0,some 0,some 1,none,())

def bill (i : Fin 5) := if i=1 ∨ i=4 then 28 else 12

theorem seeds : ∀ i, Adapt.Example.seed i (point i) ≠ 0 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem table : ∀ i, allAt i (cash i) (point i) = bill i := by
  intro i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with h|h|h|h|h <;>
    subst i <;> decide +kernel

end Ternary.Active.Refine.Cascade.Crossing.Test
