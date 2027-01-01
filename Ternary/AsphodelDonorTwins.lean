import Ternary.AsphodelDonorContradiction

/-! The second owners serve both selected letters. -/
namespace Ternary.AsphodelDonor
open Cycle Lift
set_option maxHeartbeats 15520000
set_option maxRecDepth 15526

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
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
def Twin (L : List (Box d)) (z : Window d) (i j k : Fin d)
    (a t v0 v1 : Ink) (b : Box d) : Prop :=
  b∈units L (deck z i j k a t v0) ∧ b∈units L (deck z i j k a t v1)

theorem twins (h : Double L) (p : RowAt L z i j k l a t x)
    (m : b∈units L z) (s : Seats L (child z k t) b f)
    (y0 : axis z j=some y) (w0 : countAt L (child z j u)=0) :
    Twin L z i j k a t y u f :=
  edge_sites h p.fan m s y0 w0

end Ternary.AsphodelDonor
