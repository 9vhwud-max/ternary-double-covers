import Ternary.GroveInsertBounds

/-! Filling a stack for any distinct list of symbols. -/
namespace Ternary.GroveInsert
open Cycle Lift
set_option maxHeartbeats 9480000
set_option maxRecDepth 9486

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
theorem insert (v : Match s f L) (b : 2*L.length<P.keys.length)
    (a : n*P.keys.length≤m*L.length) (d : z∉D)
    (h : Level R s m n D) : Level R s m n (z::D) := by
  obtain ⟨Q,g,T,X,w,hx,ht⟩ := h
  obtain ⟨Y,e,hy,j⟩ := GroveLabels.unused v b z
  refine ⟨tensor Q P,GroveLabels.add Q P g f,old T P++layer Q z L,
    rect X Y,GroveForest.merge w v d j e,?_,?_⟩
  · change (tensor Q P).keys.length≤2^(z::D).length*(rect X Y).length
    rw [GroveForest.cells,List.length_cons,ForkCells.length]
    exact vacancies hx hy
  rw [List.length_cons,GroveForest.cells,GroveForest.length]
  exact rows ht a

theorem fill (v : Match s f L) (b : 2*L.length<P.keys.length)
    (a : n*P.keys.length≤m*L.length) (d : D.Nodup) : Level R s m n D := by
  induction D with
  | nil => exact GroveRead.start R s m n
  | cons z D ih =>
    obtain ⟨j,k⟩ := List.nodup_cons.mp d
    exact insert v b a j (ih k)

end Ternary.GroveInsert
