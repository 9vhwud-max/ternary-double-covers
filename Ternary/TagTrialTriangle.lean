import Ternary.TagComparisonConflict

/-! A triangle of five-cell projections obstructs routing. -/
namespace Ternary.TagTrial
open Cycle Lift
set_option maxHeartbeats 7700000
set_option maxRecDepth 7706

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}
open TagComparison (SquarePlus)
open Pinejay (Connected)
open Dawnfinch (dot sign)

theorem path {E : Hue → Hue → Prop} {x y : Hue} (s : SquarePlus E 2 2)
    (p : Connected E x y) : Connected Ospreyjay.profile x y := by
  intro A B t
  apply p
  intro a b h
  exact t a b (fun w => h (s a b w))

theorem triangle {L : List (Box d)} {i j l : Fin d} (x : i≠j) (y : i≠l) (z : j≠l)
    (p : SquarePlus (projection L i j) 2 2)
    (q : SquarePlus (projection L i l) 2 2)
    (r : SquarePlus (projection L j l) 2 2)
    (e : Colors d) : ¬Stonjay.Routed L e := by
  intro h
  exact Ospreyjay.no_route _ _ _
    ⟨path p (h i j x),path q (h i l y),path r (h j l z)⟩

end Ternary.TagTrial
