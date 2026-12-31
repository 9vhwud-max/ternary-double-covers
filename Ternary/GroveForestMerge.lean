import Ternary.GroveForestVacant

/-! The next partial stack of slice families. -/
namespace Ternary.GroveForest
open Cycle Lift
set_option maxHeartbeats 9470000
set_option maxRecDepth 9476

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice after)
open GroveRoot (left right tagL tagR)
variable {s : R.Key → Nat} {f : P.Key → Nat} {g : Q.Key → Nat}
open GroveLabels (Shift Match column)
variable {L : List (Slice R P)} {D : List R.Key}
  {T : List (R.Key × Slice R Q)} {X : List Q.Key}
open GroveRead (Stack Level view)
variable {i z : R.Key} {Y : List P.Key}
open GroveLive (old)
open GroveEcho (layer)
theorem merge (u : Stack s g D T X) (v : Match s f L) (d : z∉D)
    (a : ∀ e∈L, e.key z∉Y) (e : Y.Nodup) :
    Stack s (GroveLabels.add Q P g f) (z::D)
      (old T P++layer Q z L) (rect X Y) :=
  ⟨fun _ h => (range u v z _ h).1,fun _ h => (range u v z _ h).2,
    GroveEcho.joint u v d,ForkCells.distinct u.spare e,disjoint u a⟩

theorem length (T : List (R.Key × Slice R Q)) (z : R.Key) (L : List (Slice R P)) :
    (old T P++layer Q z L).length=T.length*P.keys.length+Q.keys.length*L.length := by
  rw [List.length_append,GroveLive.count,GroveEcho.count]

theorem cells (Q P : Floor) :
    (tensor Q P).keys.length=Q.keys.length*P.keys.length := ForkCells.length _ _

end Ternary.GroveForest
