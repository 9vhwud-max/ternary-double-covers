import Ternary.AsphodelThirdReverse

/-! Two paired donors cannot both reach one off-diagonal. -/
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
theorem collision (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y)
    (hm : m≠x) (hn : n≠x) (mn : m≠n) (hr : r≠y) (hs : s≠y) (rs : r≠s)
    (one : Shallow L z i j k l a m r) (two : Shallow L z i j k l a n s)
    {v0 v1 : Ink} (ne : v0≠v1)
    (pf : Twin L z i j k a t v0 v1 f) (pg : Twin L z i j l a u v0 v1 g)
    (fr : omission (axis f l)≠r) (gm : omission (axis g k)≠m) : False := by
  have fg : f≠g := by
    intro e
    exact AsphodelPassage.disjoint h p q f pf.1 (e.symm ▸ pg.1)
  exact no_stack (j:=j) (fun w => site z i j k l a w m r)
    (fun _ => at_letter p.fan.right.ik p.jl p.fan.ij)
    (fun _ _ => at_other p.fan.right.ik p.jl p.fan.ij)
    one (fun w => both_rows h p q hm hn mn hr hs rs w (two w))
    ne fg (row_mark h p pf.1).2.1 (row_mark h q pg.1).2.1
    (send h p pf.1 hm fr) (send h p pf.2 hm fr)
    (meet h p q pg.1 hr gm) (meet h p q pg.2 hr gm)

end Ternary.AsphodelThird
