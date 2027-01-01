import Ternary.AsphodelCircuitEither

/-! The diagonally opposite corner forces a paired mark at this corner. -/
namespace Ternary.AsphodelTrace
open Cycle Lift
set_option maxHeartbeats 15510000
set_option maxRecDepth 15516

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
theorem both_rows (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y)
    (hm : m≠x) (hn : n≠x) (mn : m≠n) (hr : r≠y) (hs : s≠y) (rs : r≠s)
    (d0 : Ink) (cap : countAt L (site z i j k l a d0 n s)≤2) :
    ∃ b∈units L (site z i j k l a d0 m r), isPair (axis b j)=1 := by
  apply force_side (v:=deck z i j k a t d0) (w:=deck z i j l a u d0)
    (p.fan.opened d0) (q.fan.opened d0) cap
    (AsphodelPassage.disjoint h p q) (send_either h p hm hn rs)
  rw [site_rev p.kl,site_rev (z:=z) (t:=n) p.kl]
  exact send_either h q hr hs mn

end Ternary.AsphodelTrace
