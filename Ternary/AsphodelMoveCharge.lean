import Ternary.AsphodelMoveRetain

/-! Count excess on the two specified source slices. -/
namespace Ternary.AsphodelMove
open Cycle Lift
set_option maxHeartbeats 15600000
set_option maxRecDepth 15606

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
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
/-- Only the two source panels enter this bill. -/
def strike (L : List (Box d)) (z : Window d) (i j k l : Fin d) (t u : Ink) :=
  sweep [i,j,l] (storm L) (child z k t) + sweep [i,j,k] (storm L) (child z l u)

structure Quiet (L : List (Box d)) (z : Window d) (i j k l : Fin d) (t u : Ink) : Prop where
  paid : blemish L k l z=0
  left : dirty L i k l z=0
  right : dirty L j k l z=0
  dry : strike L z i j k l t u=0

theorem panels (h : Double L) (o : Quiet L z i j k l t u) :
    Clear L (child z k t) i j l ∧ Clear L (child z l u) i j k := by
  have s := o.dry
  unfold strike at s
  exact ⟨clear_bill h (by omega),clear_bill h (by omega)⟩

end Ternary.AsphodelMove
