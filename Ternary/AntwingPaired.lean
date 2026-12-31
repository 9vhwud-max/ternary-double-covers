import Ternary.AntwingFixed

/-! Equal canonical scores at the two nearest profiles. -/
namespace Ternary.Antwing
open Cycle Lift
set_option maxHeartbeats 6760000
set_option maxRecDepth 6766

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem pairs_equal (v : Close d L) :
    value d L (d-1) 1 0 = value d L (d-1) 0 1 ∧
    value d L 1 (d-1) 0 = value d L 0 (d-1) 1 ∧
    value d L 1 0 (d-1) = value d L 0 1 (d-1) := by
  have t := v.dim
  have mid (i j k : Nat) (e : i+j+k=d) (a : i+2≤d) (b : j+2≤d) (c : k+2≤d) :=
    middle v e a b c
  have u := mid 2 1 (d-3) (by omega) (by omega) (by omega) (by omega)
  have w := mid 3 0 (d-3) (by omega) (by omega) (by omega) (by omega)
  have y := mid 2 (d-3) 1 (by omega) (by omega) (by omega) (by omega)
  have z := mid 3 (d-3) 0 (by omega) (by omega) (by omega) (by omega)
  have p := mid 1 2 (d-3) (by omega) (by omega) (by omega) (by omega)
  have q := mid 0 3 (d-3) (by omega) (by omega) (by omega) (by omega)
  have r := mid (d-3) 2 1 (by omega) (by omega) (by omega) (by omega)
  have s := mid (d-3) 3 0 (by omega) (by omega) (by omega) (by omega)
  unfold value at *
  omega

end Ternary.Antwing
