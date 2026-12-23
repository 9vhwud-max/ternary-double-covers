import Ternary.CedarNeed

/-! Finite lower frontiers. Only domination is used; no claim of realizability for individual entries. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 52000000

def minima (i : Fin 5) : List Bits :=
  match i.val with
  | 0 => [(2,0,0,0,0,3),
          (1,0,0,0,4,0),
          (2,0,0,0,3,0),
          (1,0,4,0,0,0),
          (2,0,3,0,0,0),
          (0,3,0,0,4,0),
          (0,0,4,3,0,0),
          (0,0,3,0,4,0),
          (0,0,4,0,3,0),
          (1,0,0,3,3,0),
          (1,3,3,0,0,0),
          (0,3,0,3,0,3),
          (0,0,3,0,3,3)]
  | 1 => [(0,2,0,0,3,0),
          (0,1,0,0,0,4),
          (0,2,0,0,0,3),
          (0,1,4,0,0,0),
          (0,2,3,0,0,0),
          (3,0,0,0,0,4),
          (0,0,4,3,0,0),
          (0,0,3,0,0,4),
          (0,0,4,0,0,3),
          (0,1,0,3,0,3),
          (3,1,3,0,0,0),
          (3,0,0,3,3,0),
          (0,0,3,0,3,3)]
  | 2 => [(0,2,0,0,3,0),
          (0,1,0,0,0,4),
          (0,2,0,0,0,3),
          (0,1,4,0,0,0),
          (0,2,3,0,0,0),
          (3,0,0,0,0,4),
          (0,0,4,3,0,0),
          (0,0,3,0,0,4),
          (0,0,4,0,0,3),
          (0,1,0,3,0,3),
          (3,1,3,0,0,0),
          (3,0,0,3,3,0),
          (0,0,3,0,3,3)]
  | 3 => [(0,0,3,2,0,0),
          (0,0,0,1,0,4),
          (0,0,0,2,0,3),
          (0,0,0,1,4,0),
          (0,0,0,2,3,0),
          (3,0,0,0,0,4),
          (0,3,0,0,4,0),
          (0,0,0,0,3,4),
          (0,0,0,0,4,3),
          (0,3,0,1,0,3),
          (3,0,0,1,3,0),
          (3,3,3,0,0,0),
          (0,0,3,0,3,3)]
  | _ => [(0,0,2,2,0,0),
          (0,4,0,0,4,0),
          (4,0,0,0,0,4),
          (0,3,0,2,0,3),
          (3,0,0,2,3,0),
          (0,0,2,0,3,3),
          (3,3,2,0,0,0),
          (0,0,1,0,3,4),
          (0,3,0,1,0,4),
          (0,0,1,0,4,3),
          (3,0,0,1,4,0),
          (0,4,0,1,0,3),
          (4,0,0,1,3,0),
          (3,4,1,0,0,0),
          (4,3,1,0,0,0),
          (0,3,0,0,3,3),
          (3,3,0,0,0,3),
          (3,0,0,0,3,3),
          (3,3,0,0,3,0)]

private theorem safe0 : secure (project (seed 5 pairs8) 0) (minima 0) = true := by
  decide +kernel

private theorem safe1 : secure (project (seed 5 pairs8) 1) (minima 1) = true := by
  decide +kernel

private theorem safe2 : secure (project (seed 5 pairs8) 2) (minima 2) = true := by
  decide +kernel

private theorem safe3 : secure (project (seed 5 pairs8) 3) (minima 3) = true := by
  decide +kernel

private theorem safe4 : secure (project (seed 5 pairs8) 4) (minima 4) = true := by
  decide +kernel

theorem safe (i : Fin 5) : secure (project (seed 5 pairs8) i) (minima i) = true := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4

end Ternary.Cedar
