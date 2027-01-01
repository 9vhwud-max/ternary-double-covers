import Ternary.AsphodelMateOrder

/-! The other cross omission is prescribed. -/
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
theorem other_forces (g : Upright L) (p : On L v i)
    (q : On L v j) (ij : i≠j) (di : ThirdAt L v i D)
    (ej : ThirdAt L v j E) (mb : b∈units L v)
    (ea : omission (axis E i)≠omission (axis b i)) :
    omission (axis D j)=omission (axis b j) := by
  obtain ⟨C,bc⟩ := take_mate g p mb
  have cm := (in_seats bc).mpr (Or.inr rfl)
  have hi := avoid mb (at_on g p mb)
  have hj := avoid mb (at_on g q mb)
  by_cases dy : omission (axis D j)=omission (axis b j)
  · exact dy
  exact (no_same g p q ij di ej cm hi hj (apart g p bc).symm
    (apart g q bc).symm dy ea).elim

end Ternary.AsphodelMate
