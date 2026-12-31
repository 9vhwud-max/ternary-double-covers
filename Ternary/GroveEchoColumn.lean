import Ternary.GroveEchoLayer

/-! The new layer uses an independent copy of the matching. -/
namespace Ternary.GroveEcho
open Cycle Lift
set_option maxHeartbeats 9460000
set_option maxRecDepth 9466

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
theorem distinct (h : Match s f L) (Q : Floor) (z i : R.Key) :
    (view (layer Q z L) i).Nodup := by
  have l := ForkCells.image Q.keys L id (fun e => e.key i)
  rw [List.map_id] at l
  have j := ForkCells.distinct (ForkBoard.distinct Q) (h.distinct i)
  have u := GroveSpine.inject (fun a => (z,a)) j (fun _ _ k => (Prod.mk.inj k).2)
  unfold column at u
  rw [←l,List.map_map] at u
  rw [view,layer,List.map_map]
  exact u

theorem joint (u : Stack s g D T X) (v : Match s f L) (d : z∉D) (i : R.Key) :
    (view (old T P++layer Q z L) i).Nodup := by
  rw [view,List.map_append]
  apply Maskedowl.seam (GroveLive.distinct u P i) (distinct v Q z i)
  intro w a b
  obtain ⟨j,n,rfl⟩ := List.mem_map.mp a
  obtain ⟨k,m,e⟩ := List.mem_map.mp b
  have p : j.1∈D := (GroveLive.lift u P f j n).1
  have r : k.1=z := (lift v Q g z k m).1
  exact d (by rw [←r,(Prod.mk.inj e).1]; exact p)

end Ternary.GroveEcho
