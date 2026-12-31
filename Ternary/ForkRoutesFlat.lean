import Ternary.ForkRegionFixed

/-! Parallel transport of the waiting and completed lists. -/
namespace Ternary.ForkRoutes
open Cycle Lift
set_option maxHeartbeats 9290000
set_option maxRecDepth 9296

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)
open ForkLetters (Clears Good Modular digit)
variable {f : P.Key → Nat} {g : Q.Key → Nat} {b : Q.Key}
def liftAt (U : List (Seat P)) (b : Q.Key) := pair U [atKey Q b]

theorem count (U : List (Seat P)) (b : Q.Key) :
    (liftAt (Q:=Q) U b).length=U.length := by
  simp [liftAt,ForkTrail.total]

theorem stable (U : List (Seat P)) (b : Q.Key) :
    weight (liftAt (Q:=Q) U b)=weight U := by
  rw [liftAt,ForkTrail.areas,ForkTrail.one]
  exact Nat.mul_one _

theorem wait {U : List (Seat P)} (u : ∀ p∈U, Modular f p) (v : Clears g b)
    (r : Nat) : ∀ p∈liftAt (Q:=Q) U b, Modular (digit f g r) p := by
  intro p h
  obtain ⟨a,m,c,n,rfl⟩ := ForkTrail.members h
  obtain rfl := List.mem_singleton.mp n
  exact ForkRegion.retained (u _ m) v r

theorem keep {U : List (Seat P)} (u : ∀ p∈U, Good f p) (v : Clears g b)
    (r : Nat) : ∀ p∈liftAt (Q:=Q) U b, Good (digit f g r) p := by
  intro p h
  obtain ⟨a,m,c,n,rfl⟩ := ForkTrail.members h
  obtain rfl := List.mem_singleton.mp n
  exact ForkRegion.fixed (u _ m) v r

end Ternary.ForkRoutes
