import Ternary.ForkRoutesFlat

/-! The expanded row and its pitch guarantee. -/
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
def expand (W : List (Seat P)) (p : Seat P) (V : List (Seat Q)) (b : Q.Key) :=
  liftAt (Q:=Q) W b++pair [p] V

theorem size (W : List (Seat P)) (p : Seat P) (V : List (Seat Q)) (b : Q.Key) :
    (expand W p V b).length=W.length+V.length := by
  simp only [expand,List.length_append,count,ForkTrail.total,List.length_singleton,Nat.one_mul]

theorem volume (W : List (Seat P)) (p : Seat P) (V : List (Seat Q)) (b : Q.Key) :
    weight (expand W p V b)=weight W+p.zone.length*weight V := by
  rw [expand,ForkTrail.plus,stable,ForkTrail.areas,ForkTrail.one]

theorem grow {W : List (Seat P)} {p : Seat P} {V : List (Seat Q)}
    (u : ∀ w∈W, Good f w) (m : Modular f p) (v : Clears g b)
    (k : ∀ q∈V, Good g q) :
    ∀ w∈expand W p V b, Good (digit f g p.zone.length) w := by
  intro w s
  rcases List.mem_append.mp s with l|l
  · exact keep u v _ _ l
  obtain ⟨a,i,q,j,rfl⟩ := ForkTrail.members l
  obtain rfl := List.mem_singleton.mp i
  exact ForkRegion.decode m (k _ j)

end Ternary.ForkRoutes
