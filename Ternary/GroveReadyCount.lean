import Ternary.GroveStageAligned

/-! Lower bounding an average by a prescribed sublist. -/
namespace Ternary.GroveReady
open Cycle Lift
set_option maxHeartbeats 9570000
set_option maxRecDepth 9576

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
open GrovePath (Entry Sound body Move active quiet)
open GroveClass (Row)
variable {D : Room k F} {Z : List D.board.Key} {H : List (Slice D.board P)}
  {x y : P.Key} {E : Entry P}
open GroveStage (Short Aligned)
variable {C : P.Key → Entry P}
def sumAt (f : α → Nat) (L : List α) : Nat := (L.map f).sum

theorem cons (f : α → Nat) (x : α) (L : List α) :
    sumAt f (x::L)=f x+sumAt f L := by simp [sumAt]

theorem constant {g : α → Nat} {L : List α} (h : ∀ x∈L, g x=k) :
    sumAt g L=k*L.length := by
  induction L with
  | nil => simp [sumAt]
  | cons x L ih =>
    rw [cons,h x (by simp),ih (fun y m => h _ (List.mem_cons_of_mem _ m)),
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem portion {g : P.Key → Nat} {V : List P.Key}
    (h : V.Nodup) (d : ∀ x∈V, g x=k) :
    k*V.length≤sumAt g P.keys := by
  obtain ⟨W,w⟩ := GroveSpine.complement (V:=P.keys) h (fun z _ => P.all z)
  rw [←constant d,sumAt,sumAt,←List.Perm.sum_nat (w.map g),List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

end Ternary.GroveReady
