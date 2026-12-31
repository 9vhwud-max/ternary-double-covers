import Ternary.GroveSeedCompose

/-! A slice with a fixed left key. -/
namespace Ternary.GroveRoot
open Cycle Lift
set_option maxHeartbeats 9410000
set_option maxRecDepth 9416

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
def left (P Q : Floor) (a : P.Key) : Slice Q (tensor P Q) where
  key := fun z => (a,z)
  box := fun b => glue (P.box a) b
  point := fun x => (splitPoint Q.d P.d x).2
  factor := fun x => hit (P.box a) (splitPoint Q.d P.d x).1
  inj := fun _ _ h => (Prod.mk.inj h).2
  cell := fun _ => rfl
  law := fun b x => glue_hit _ b x

def tagL (P : Floor) (a : P.Key) (e : Slice R Q) : Slice R (tensor P Q) :=
  after (left P Q a) e

theorem lkey (a : P.Key) (e : Slice R Q) (i : R.Key) :
    (tagL P a e).key i=(a,e.key i) := rfl

end Ternary.GroveRoot
