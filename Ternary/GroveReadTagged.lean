import Ternary.GroveLabelsMatch

/-! A stack of slice families together with unused tail keys. -/
namespace Ternary.GroveRead
open Cycle Lift
set_option maxHeartbeats 9440000
set_option maxRecDepth 9446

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
def view (T : List (R.Key × Slice R Q)) (i : R.Key) :=
  T.map fun u => (u.1,u.2.key i)

structure Stack (s : R.Key → Nat) (g : Q.Key → Nat) (D : List R.Key)
    (T : List (R.Key × Slice R Q)) (X : List Q.Key) : Prop where
  labels : ∀ u∈T, u.1∈D
  shift : ∀ u∈T, Shift s g u.2
  distinct : ∀ i, (view T i).Nodup
  spare : X.Nodup
  avoids : ∀ u∈T, u.2.key u.1∉X

theorem forbidden (h : Stack s g D T X) (i : R.Key) (x : Q.Key) (a : x∈X) :
    (i,x)∉view T i := by
  intro u
  obtain ⟨⟨j,e⟩,l,r⟩ := List.mem_map.mp u
  change (j,e.key i)=(i,x) at r
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
  exact h.avoids _ l a

end Ternary.GroveRead
