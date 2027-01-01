import Ternary.AsphodelSquareDefinitions

/-! Changing a source or moving along an exposed row. -/
namespace Ternary.AsphodelSquare
open Cycle Lift
set_option maxHeartbeats 15470000
set_option maxRecDepth 15476

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
theorem at_source (ik : i≠k) (jk : j≠k) :
    site z i j k l a y t u=child (Moorhen.square (child z k t) i j a y) l u := by
  unfold site cross Moorhen.square child
  rw [put_comm _ i k _ _ ik,put_comm _ j k _ _ jk]

theorem at_other (jk : j≠k) (jl : j≠l) (ij : i≠j) :
    child (site z i j k l a r t u) j y=site z i j k l a y t u := by
  unfold site cross Moorhen.square child
  rw [put_comm _ l j _ _ jl.symm,put_comm _ k j _ _ jk.symm,put_comm _ i j _ _ ij,
    put_twice]

theorem at_letter (jk : j≠k) (jl : j≠l) (ij : i≠j) :
    axis (site z i j k l a y t u) j=some y := by
  unfold site cross Moorhen.square child
  rw [axis_put_other _ _ _ _ jl.symm,axis_put_other _ _ _ _ jk.symm,
    axis_put_other _ _ _ _ ij,axis_put_self]

end Ternary.AsphodelSquare
