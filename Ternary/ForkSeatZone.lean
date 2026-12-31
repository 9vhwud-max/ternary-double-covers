import Ternary.ForkCutProduct

/-! One live occurrence has its own partition of reserved cells. -/
namespace Ternary.ForkSeat
open Cycle Lift
set_option maxHeartbeats 9230000
set_option maxRecDepth 9236

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
structure Seat (P : Floor) where
  live : Box P.d
  zone : List P.Key
  distinct : zone.Nodup
  cut : Extract (zone.map P.box) live

variable {P Q : Floor}

def atKey (P : Floor) (x : P.Key) : Seat P where
  live := P.box x
  zone := [x]
  distinct := by simp
  cut := ForkCut.single _

def cross (p : Seat P) (q : Seat Q) : Seat (tensor P Q) where
  live := glue p.live q.live
  zone := rect p.zone q.zone
  distinct := ForkCells.distinct p.distinct q.distinct
  cut := by
    change Extract ((rect p.zone q.zone).map (fun z => glue (P.box z.1) (Q.box z.2))) _
    rw [ForkBoard.chart]
    exact ForkCut.both p.cut q.cut

theorem range {p : Seat P} {q : Seat Q} {x : P.Key} {y : Q.Key} :
    (x,y)∈(cross p q).zone ↔ x∈p.zone ∧ y∈q.zone :=
  ForkCells.member

end Ternary.ForkSeat
