import Ternary.GroveReadEmpty

/-! Lifting earlier layers through all keys of an independent block. -/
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
def old (T : List (R.Key × Slice R Q)) (P : Floor) :
    List (R.Key × Slice R (tensor Q P)) :=
  (rect T P.keys).map fun b => (b.1.1,tagR P b.1.2 b.2)

theorem count (T : List (R.Key × Slice R Q)) (P : Floor) :
    (old T P).length=T.length*P.keys.length := by
  rw [old,List.length_map,ForkCells.length]

theorem find {u : R.Key × Slice R (tensor Q P)} (h : u∈old T P) :
    ∃ a∈T, ∃ b : P.Key, u=(a.1,tagR P a.2 b) := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
  exact ⟨a,(ForkCells.member.mp m).1,b,rfl⟩

theorem lift (h : Stack s g D T X) (P : Floor) (f : P.Key → Nat) :
    ∀ u∈old T P, u.1∈D ∧ Shift s (GroveLabels.add Q P g f) u.2 := by
  intro u p
  obtain ⟨a,m,b,rfl⟩ := find p
  exact ⟨h.labels _ m,GroveLabels.tagRight (h.shift _ m) b f⟩

end Ternary.GroveLive
