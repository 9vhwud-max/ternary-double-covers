import Ternary.GroveSumTrade

/-! All board cells other than the root are available as inputs. -/
namespace Ternary.GroveJoin
open Cycle Lift
set_option maxHeartbeats 9530000
set_option maxRecDepth 9536

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice)
open GroveLabels (Shift Match column)
open ForkSeat (Seat boxes)
open ForkLetters (Clears Good)
open ForkChart (Trade)
open ForkProof (Room)
variable {F A : Nat} {s : R.Key → Nat} {f : P.Key → Nat}
  {L : List (Slice R P)}
open GroveSum (embed)
theorem split (R : Floor) (a : R.Key) :
    ∃ Z : List R.Key, (a::Z).Perm R.keys := by
  have n : [a].Nodup := by simp
  exact GroveSpine.complement (V:=R.keys) n (fun z _ => R.all z)

theorem full {a : R.Key} {Z : List R.Key} (d : (a::Z).Perm R.keys)
    (e : Slice R P) : (e.key a::Z.map e.key).Nodup :=
  GroveSpine.inject _ (d.nodup_iff.mpr (ForkBoard.distinct R)) e.inj

theorem inside {a : R.Key} {Z : List R.Key} (d : (a::Z).Perm R.keys)
    (e : Slice R P) (p : Seat R) (z : P.Key) (h : z∈(embed e p).zone) :
    z∈e.key a::Z.map e.key := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  have j := d.mem_iff.mpr (R.all i)
  exact List.mem_map.mpr ⟨i,j,rfl⟩

end Ternary.GroveJoin
