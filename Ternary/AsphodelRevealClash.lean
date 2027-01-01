import Ternary.AsphodelMiddleSide

/-! Two opposing owners and one centre cannot fit. -/
namespace Ternary.AsphodelReveal
open Cycle Lift
set_option maxHeartbeats 15550000
set_option maxRecDepth 15556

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
open AsphodelThird
open AsphodelMiddle
theorem overlap_centre (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y)
    (firm : Firm L [k,l] z) (hm : m≠x) (hr : r≠y)
    {v0 v1 : Ink} (pf : Twin L z i j k a t v0 v1 f) (pg : Twin L z i j l a u v0 v1 g)
    (mf : f∈units L (child z k t)) (mg : g∈units L (child z l u))
    (fx : omission (axis f k)=x) (gy : omission (axis g l)=y)
    (sz : b∈units L z) (sc : b∈units L (cross z k l m r))
    (fr : omission (axis f l)≠r) (gm : omission (axis g k)≠m) : False := by
  have fg : f≠g := by
    intro e
    exact AsphodelPassage.disjoint h p q f pf.1 (e.symm ▸ pg.1)
  have e := side_to_corner q mg gy hr gm
  rw [cross_rev q.kl] at e
  exact three (corner_clean firm m r) sc (side_to_corner p mf fx hm fr) e
    (off_centre p sz fx) (off_centre q sz gy) fg

end Ternary.AsphodelReveal
