import Ternary.GrovePointVertical

/-! Adding one new line for each unused tail key. -/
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
def allLines (T : List (R.Key × Slice R Q)) (X : List Q.Key) :=
  vertical T++X.map (right R Q)

theorem count (T : List (R.Key × Slice R Q)) (X : List Q.Key) :
    (allLines T X).length=T.length+X.length := by
  rw [allLines,vertical,List.length_append,List.length_map,List.length_map]

theorem fresh (h : Stack s g D T X) (i : R.Key) :
    (column (allLines T X) i).Nodup := by
  have e : column (allLines T X) i=view T i++X.map (fun x => (i,x)) := by
    unfold allLines
    rw [column,List.map_append,←projected T i]
    congr 1
    exact List.map_map
  rw [e]
  apply Maskedowl.seam (h.distinct i)
    (GroveSpine.inject (fun x => (i,x)) h.spare (fun _ _ k => (Prod.mk.inj k).2))
  intro w m p
  obtain ⟨x,l,rfl⟩ := List.mem_map.mp p
  exact GroveRead.forbidden h i _ l m

theorem matched (h : Stack s g D T X) :
    Match s (GroveLabels.add R Q s g) (allLines T X) := by
  refine ⟨?_,fresh h⟩
  intro e k
  rcases List.mem_append.mp k with j|j
  · exact (correct h).shift _ j
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp j
  exact GroveLabels.fresh s g x

end Ternary.GrovePoint
