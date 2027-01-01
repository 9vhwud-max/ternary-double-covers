import Ternary.AsphodelRevealClash

/-! One original owner is present on each diagonal. -/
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
theorem two_diagonals (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y) (sb : b∈units L z)
    (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (mn : m≠t) (rs : r≠u) :
    b∈units L (cross z k l t u) ∧ ∃ e∈units L z, e∈units L (cross z k l m r) := by
  obtain ⟨e,s⟩ := mate _ (show (units L z).length=2 from end_point h p.fan.left) sb
  have mk := p.fan.left.end_tick
  have ml := q.fan.left.end_tick
  have se := (in_seats (show Seats L z b e from s)).mpr (Or.inr rfl)
  refine ⟨common_corner sb ml bk bl,e,se,common_corner se ml ?_ ?_⟩
  · exact AsphodelBoth.complement h mk s p.centre bk (not_start p.fan.left p.centre).symm m mn
  exact AsphodelBoth.complement h ml s q.centre bl (not_start q.fan.left q.centre).symm r rs

end Ternary.AsphodelReveal
