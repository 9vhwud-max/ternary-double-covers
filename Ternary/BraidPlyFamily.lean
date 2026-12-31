import Ternary.BraidLocalFinish

/-! One physical entry at every key of a partition. -/
namespace Ternary.BraidPly
open Cycle Lift
set_option maxHeartbeats 9700000
set_option maxRecDepth 9706

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
open BraidTree (gain)
variable {C : P.Key → Entry P} {D : Q.Key → Entry Q}
  {f : P.Key → Nat} {g : Q.Key → Nat} {G j : Nat}
open BraidSites (Small combine)
open BraidKeys (value Mean Credit)
structure Family where
  board : Floor
  rows : board.Key → Entry board
  sound : ∀ x, Sound x (rows x)

def init (B : Portal k F A) : Family := ⟨B.board,B.rows,B.sound⟩

def zero : Family :=
  ⟨ForkBoard.unit,GrovePath.quiet ForkBoard.unit,GrovePath.silent ForkBoard.unit⟩

def more (X Y : Family) : Family :=
  ⟨tensor X.board Y.board,BraidTree.next X.rows Y.rows,BraidTree.applies X.sound Y.sound⟩

theorem axes (X Y : Family) : (more X Y).board.d=Y.board.d+X.board.d := rfl

theorem size (X Y : Family) :
    (more X Y).board.keys.length=X.board.keys.length*Y.board.keys.length :=
  GroveForest.cells _ _

end Ternary.BraidPly
