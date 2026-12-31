import Ternary.GroveRootLeft

/-! A slice with a fixed right key. -/
namespace Ternary.GroveRoot
open Cycle Lift
set_option maxHeartbeats 9410000
set_option maxRecDepth 9416

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
def right (P Q : Floor) (b : Q.Key) : Slice P (tensor P Q) where
  key := fun z => (z,b)
  box := fun a => glue a (Q.box b)
  point := fun x => (splitPoint Q.d P.d x).1
  factor := fun x => hit (Q.box b) (splitPoint Q.d P.d x).2
  inj := fun _ _ h => (Prod.mk.inj h).1
  cell := fun _ => rfl
  law := fun a x => (glue_hit a (Q.box b) x).trans (Nat.mul_comm _ _)

def tagR (Q : Floor) (e : Slice R P) (b : Q.Key) : Slice R (tensor P Q) :=
  after (right P Q b) e

theorem rkey (e : Slice R P) (b : Q.Key) (i : R.Key) :
    (tagR Q e b).key i=(e.key i,b) := rfl

end Ternary.GroveRoot
