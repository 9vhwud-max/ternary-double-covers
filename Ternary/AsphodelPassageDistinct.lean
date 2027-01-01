import Ternary.AsphodelPassageRow

/-! Distinct moving axes supply disjoint rows. -/
namespace Ternary.AsphodelPassage
open Cycle Lift
set_option maxHeartbeats 15490000
set_option maxRecDepth 15496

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
theorem outer (h : Double L) (p : RowAt L z i j k l a t x)
    (hb : b∈units L (deck z i j k a t y)) (hu : axis z l=some u) :
    omission (axis b l)≠u := by
  have ax : axis (deck z i j k a t y) l=some u := by
    unfold deck Moorhen.square child
    rw [axis_put_other _ _ _ _ p.il,axis_put_other _ _ _ _ p.jl,
      axis_put_other _ _ _ _ p.kl,hu]
  exact skip hb (outer_pair h p.fan hb p.first p.second) ax

theorem disjoint (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u r)
    (b : Box d) (hb : b∈units L (deck z i j k a t y)) :
    b∉units L (deck z i j l a u y) := by
  intro he
  exact outer h q he p.centre (common_omission h p.fan hb p.centre)

end Ternary.AsphodelPassage
