import Ternary.GroveInsertInduct

/-! Reading the stack as slices of a single product board. -/
namespace Ternary.GrovePoint
open Cycle Lift
set_option maxHeartbeats 9490000
set_option maxRecDepth 9496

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
def vertical (T : List (R.Key × Slice R Q)) : List (Slice R (tensor R Q)) :=
  T.map fun u => tagL R u.1 u.2

theorem projected (T : List (R.Key × Slice R Q)) (i : R.Key) :
    column (vertical T) i=view T i := by
  unfold column vertical
  exact List.map_map

theorem correct (h : Stack s g D T X) :
    Match s (GroveLabels.add R Q s g) (vertical T) := by
  constructor
  · intro e m
    obtain ⟨u,l,rfl⟩ := List.mem_map.mp m
    exact GroveLabels.tagLeft (h.shift _ l) _ _
  intro i
  rw [projected]
  exact h.distinct i

end Ternary.GrovePoint
