import Ternary.GroveLivePrior

/-! Injective column evaluation on the lifted layers. -/
namespace Ternary.GroveLive
open Cycle Lift
set_option maxHeartbeats 9450000
set_option maxRecDepth 9456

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
def rotate (u : (α × β) × γ) : α × (β × γ) := (u.1.1,u.1.2,u.2)

theorem turn (u v : (α × β) × γ) (e : rotate u=rotate v) : u=v := by
  obtain ⟨⟨a,b⟩,c⟩ := u
  obtain ⟨⟨x,y⟩,z⟩ := v
  simp [rotate] at e
  rw [e.1,e.2.1,e.2.2]

theorem distinct (h : Stack s g D T X) (P : Floor) (i : R.Key) :
    (view (old T P) i).Nodup := by
  have l := ForkCells.image T P.keys (fun a => (a.1,a.2.key i)) id
  rw [List.map_id] at l
  have j := ForkCells.distinct (h.distinct i) (ForkBoard.distinct P)
  have u := GroveSpine.inject rotate j turn
  unfold view at u
  rw [←l,List.map_map] at u
  rw [view,old,List.map_map]
  exact u

end Ternary.GroveLive
