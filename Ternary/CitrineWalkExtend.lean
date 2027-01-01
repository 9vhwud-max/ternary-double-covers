import Ternary.CitrineMixedBudget

/-! One new gate at a controlled overhead. -/
namespace Ternary.CitrineWalk
open Cycle Lift
set_option maxHeartbeats 12700000
set_option maxRecDepth 12706

open ForkBoard (Floor tensor)
open ForkSeat (Seat)
open GrovePath (Entry Sound Move)
open GroveStage (Short Aligned)
open GroveBulk (Portal)
open BraidLine (attach)
open BraidSites (Small combine)
open BraidPly (Family more expand)
open BraidDeep (Meter goes Rise Sync)
open BraidPlan (Via)
open BraidSupply (connect)
open MyrrhBloom (Gate)
variable {k F G A B m n i j t d a b u v w g : Nat} {X Y : Family}
variable {S : Meter X} {T : Meter Y} {x y z : X.board.Key}
variable {d' a' b' : Nat} {l l' r r' : Y.board.Key}
open CitrineRange (Limit Rule Read limit stationary changes)
open ReefPair (Coloring)
open BraidKeys (Mean)
open ReefNumber (Yield)
variable {J H L M R D N h s : Nat}
open CitrineBranch (Supply moreRoom)
theorem adjoin (b : Supply n J) (P : Gate k F m) (p : 0<n) (q : 0<m) (r : 0<M)
    (u : k=2*m) (e : k≤n*M) (f : F≤M) (h : P.portal.board.d≤n*M) :
    Supply (n*m) (8*M*J) := by
  obtain ⟨Y,T,G,A,s,v,d,pg,g,pa,a⟩ := b
  have j := Nat.lt_of_lt_of_le pg g
  have pk : 0<k := by omega
  have pf := GroveBulk.positive P.portal
  obtain ⟨S,t⟩ := CitrineJoint.level P pk s
  refine ⟨_,_,_,_,t,CitrineJoint.mean P v,?_,Nat.mul_pos pf pg,CitrineMixed.signal f g,
    Nat.lt_of_lt_of_le (Nat.mul_pos pk pf) (Nat.le_add_right _ _),
    CitrineMixed.height p j r f a e g u⟩
  rw [CitrineJoint.width]
  exact CitrineMixed.dimension u q j r h d

end Ternary.CitrineWalk
