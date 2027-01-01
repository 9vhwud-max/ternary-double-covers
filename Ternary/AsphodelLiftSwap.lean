import Ternary.AsphodelLiftBound

/-! The same charge works for both opening orders. -/
namespace Ternary.AsphodelLift
open Cycle Lift
set_option maxHeartbeats 15610000
set_option maxRecDepth 15616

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
open AsphodelMove
theorem both_orders (h : Double L) (e : Quiet L z i j k l t u)
    (sz : b∈units L z) (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u)) :
    (Forward L (child z k t) z i j k → Forward L (child z l u) z i j l → False) ∧
    (Forward L (child z k t) z j i k → Forward L (child z l u) z j i l → False) := by
  constructor
  · intro p r
    have z0 := e.dry
    have z1 := clash h p r sz bk bl e.left e.right e.paid
    omega
  rintro ⟨_,pk⟩ ⟨_,pl⟩
  obtain ⟨f,g⟩ := AsphodelMove.panels h e
  exact cannot h pk pl sz bk bl e.right e.left e.paid (clear_flip f) (clear_flip g)

end Ternary.AsphodelLift
