import Ternary.GroveEchoColumn

/-! Combining the unused target sets by a rectangle. -/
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
theorem disjoint (u : Stack s g D T X) (a : ∀ e∈L, e.key z∉Y) :
    ∀ w∈old T P++layer Q z L, w.2.key w.1∉rect X Y := by
  intro w m n
  rcases List.mem_append.mp m with p|p
  · obtain ⟨j,l,b,rfl⟩ := GroveLive.find p
    change (j.2.key j.1,b)∈rect X Y at n
    exact u.avoids j l (ForkCells.member.mp n).1
  obtain ⟨b,e,l,rfl⟩ := GroveEcho.find p
  change (b,e.key z)∈rect X Y at n
  exact a e l (ForkCells.member.mp n).2

theorem range (u : Stack s g D T X) (v : Match s f L) (z : R.Key) :
    ∀ w∈old T P++layer Q z L, w.1∈z::D ∧
      Shift s (GroveLabels.add Q P g f) w.2 := by
  intro w h
  rcases List.mem_append.mp h with l|l
  · have j := GroveLive.lift u P f _ l
    exact ⟨List.mem_cons_of_mem _ j.1,j.2⟩
  have j := GroveEcho.lift v Q g z _ l
  exact ⟨List.mem_cons.mpr (.inl j.1),j.2⟩

end Ternary.GroveForest
