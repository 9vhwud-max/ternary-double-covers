import Ternary.AsphodelKeyCollision

/-! Get an orientation relative to either original owner. -/
namespace Ternary.AsphodelMate
open Cycle Lift
set_option maxHeartbeats 16680000
set_option maxRecDepth 16686

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
open AsphodelPosition
open AsphodelPlaces
open AsphodelRemainderPair
open AsphodelThread AsphodelChoice
variable {B C D E F : Box d}
open AsphodelWarp
open AsphodelTrap
open AsphodelLedge AsphodelSquare AsphodelSplit
open AsphodelKey
theorem some_other (g : Upright L) (p : On L v i)
    (q : On L v j) (ij : i≠j) (di : ThirdAt L v i D)
    (ej : ThirdAt L v j E) (mb : b∈units L v) :
    omission (axis E i)≠omission (axis b i) ∨
      omission (axis D j)≠omission (axis b j) := by
  obtain ⟨C,bc⟩ := take_mate g p mb
  have cm := (in_seats bc).mpr (Or.inr rfl)
  have hi := avoid cm (at_on g p cm)
  have hj := avoid cm (at_on g q cm)
  by_cases a : omission (axis E i)=omission (axis b i)
  · right
    intro y
    exact no_same g p q ij di ej mb hi hj (apart g p bc) (apart g q bc)
      (by rw [y];exact apart g q bc) (by rw [a];exact apart g p bc)
  exact Or.inl a

end Ternary.AsphodelMate
