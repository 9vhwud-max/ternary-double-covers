import Ternary.CitrineBranchRate

/-! Simultaneous cost inequalities in one actual mixed cover. -/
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
theorem palette (h : F≤J) (u : A≤n*J) : F*A≤n*(J*J) := by
  exact Nat.le_trans (Nat.mul_le_mul h u) (Nat.le_of_eq (by ac_rfl))

theorem yieldAt (a : Supply n J) (v : 0<n) :
    ∃ d, d≤n*J ∧ Yield n (J*J) d := by
  obtain ⟨X,S,F,A,r,m,d,p,q,h,w⟩ := a
  have e := Nat.lt_of_lt_of_le p q
  exact ⟨_,d,ReefNumber.priced (CitrineEnter.paint r p h (palette q w)) v (Nat.mul_pos e e) m⟩

end Ternary.CitrineBranch
