import Ternary.AsphodelClashLocalized

/-! Two even arrays built from actual pairs. -/
namespace Ternary.AsphodelOffset
open Cycle Lift
set_option maxHeartbeats 15630000
set_option maxRecDepth 15636

open Lower Chart Plover
open AsphodelSquare
set_option synthInstance.maxSize 4096
def omit4 (a b c d : Fin 3) : Box 4 :=
  (Side.omitOne a,Side.omitOne b,Side.omitOne c,Side.omitOne d,())

def block (u v : Fin 3) : List (Box 4) :=
  [omit4 1 1 1 1,omit4 1 1 2 2,omit4 2 2 0 1,omit4 2 2 2 0,
   omit4 0 1 0 u,omit4 2 0 0 2,omit4 0 1 v 0,omit4 2 0 1 0]

def corner (i j k l : Fin 3) : Window 4 :=
  (some i,some j,some k,some l,())

def hits (u v i j k l : Fin 3) := countAt (block u v) (corner i j k l)

theorem first_grid : ∀ i j k l : Fin 3,
    hits 2 1 i j k l%2=0 ∧ (4≤hits 2 1 i j k l ↔ i=1 ∧ j=2 ∧ k=2 ∧ l=1) := by
  decide +kernel

end Ternary.AsphodelOffset
