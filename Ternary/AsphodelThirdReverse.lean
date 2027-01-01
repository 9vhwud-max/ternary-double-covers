import Ternary.AsphodelDonorTwins

/-! The two descriptions of a corner agree. -/
namespace Ternary.AsphodelThird
open Cycle Lift
set_option maxHeartbeats 15530000
set_option maxRecDepth 15536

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
open AsphodelDonor
def Shallow (L : List (Box d)) (z : Window d) (i j k l : Fin d)
    (a m r : Ink) : Prop :=
  ∀ w, countAt L (site z i j k l a w m r)≤2

theorem shallow_rev (kl : k≠l) (hz : Shallow L z i j k l a m r) :
    Shallow L z i j l k a r m := by
  intro y
  rw [site_rev kl.symm]; exact hz y

theorem meet (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y) (hb : b∈units L (deck z i j l a u s))
    (hr : r≠y) (to_k : omission (axis b k)≠m) :
    b∈units L (site z i j k l a s m r) := by
  rw [site_rev p.kl]
  exact send h q hb hr to_k

end Ternary.AsphodelThird
