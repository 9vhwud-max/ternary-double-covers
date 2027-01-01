import Ternary.AsphodelPassageDistinct

/-! Send a row occurrence to a specified mixed corner. -/
namespace Ternary.AsphodelCircuit
open Cycle Lift
set_option maxHeartbeats 15500000
set_option maxRecDepth 15506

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
theorem send (h : Double L) (p : RowAt L z i j k l a t x)
    (hb : b∈units L (deck z i j k a t y)) (ne : m≠x)
    (to_l : omission (axis b l)≠n) : b∈units L (site z i j k l a y m n) := by
  have e : child (deck z i j k a t y) k m=child (Moorhen.square z i j a y) k m := by
    unfold deck Moorhen.square child
    rw [put_comm _ i k _ _ p.fan.left.ik,put_comm _ j k _ _ p.fan.right.ik,put_twice,
      put_comm _ i k _ _ p.fan.left.ik,put_comm _ j k _ _ p.fan.right.ik]
  have hk : omission (axis b k)≠m := by
    rw [common_omission h p.fan hb p.centre]; exact ne.symm
  have hv := carry_letter hb (row_mark h p hb).2.2 hk
  rw [e] at hv
  exact carry_letter hv (outer_pair h p.fan hb p.first p.second) to_l

end Ternary.AsphodelCircuit
