import Ternary.GroveLiveSeparate

/-! A new layer on a separate tail block. -/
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
def layer (Q : Floor) (z : R.Key) (L : List (Slice R P)) :
    List (R.Key × Slice R (tensor Q P)) :=
  (rect Q.keys L).map fun b => (z,tagL Q b.1 b.2)

theorem count (Q : Floor) (z : R.Key) (L : List (Slice R P)) :
    (layer Q z L).length=Q.keys.length*L.length := by
  rw [layer,List.length_map,ForkCells.length]

theorem find {u : R.Key × Slice R (tensor Q P)} (h : u∈layer Q z L) :
    ∃ a : Q.Key, ∃ e∈L, u=(z,tagL Q a e) := by
  obtain ⟨⟨a,e⟩,m,rfl⟩ := List.mem_map.mp h
  exact ⟨a,e,(ForkCells.member.mp m).2,rfl⟩

theorem lift (h : Match s f L) (Q : Floor) (g : Q.Key → Nat) (z : R.Key) :
    ∀ u∈layer Q z L, u.1=z ∧ Shift s (GroveLabels.add Q P g f) u.2 := by
  intro u p
  obtain ⟨a,e,m,rfl⟩ := find p
  exact ⟨rfl,GroveLabels.tagLeft (h.shift _ m) a g⟩

end Ternary.GroveEcho
