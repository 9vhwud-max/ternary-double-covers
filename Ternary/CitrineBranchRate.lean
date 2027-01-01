import Ternary.CitrineEnterColors

/-! A budget for width and both alphabet sizes. -/
namespace Ternary.CitrineBranch
open Cycle Lift
set_option maxHeartbeats 12680000
set_option maxRecDepth 12686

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
def Supply (n J : Nat) :=
  ∃ X : Family, ∃ S : Meter X, ∃ F A,
    Rule F A 1 S ∧ Mean n X.rows ∧ X.board.d≤n*J ∧ 0<F ∧ F≤J ∧ 0<A ∧ A≤n*J

theorem one : Supply 1 1 := by
  obtain ⟨S,s⟩ := CitrineBoost.empty
  exact ⟨_,_,_,_,s,BraidLocal.unit ForkBoard.unit,by decide,by decide,by decide,
    by decide,by decide⟩

theorem moreRoom (b : Supply n J) (u : J≤L) : Supply n L := by
  obtain ⟨X,S,F,A,r,m,d,p,q,h,w⟩ := b
  have e := Nat.mul_le_mul_left n u
  exact ⟨_,_,_,_,r,m,Nat.le_trans d e,p,Nat.le_trans q u,h,Nat.le_trans w e⟩

end Ternary.CitrineBranch
