import Ternary.GroveReadTagged

/-! An empty stack on the zero-dimensional tail. -/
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
def Level (R : Floor) (s : R.Key → Nat) (m n : Nat) (D : List R.Key) :=
  ∃ Q : Floor, ∃ g : Q.Key → Nat, ∃ T : List (R.Key × Slice R Q), ∃ X,
    Stack s g D T X ∧ Q.keys.length≤2^D.length*X.length ∧
      n*D.length*Q.keys.length≤m*T.length

theorem start (R : Floor) (s : R.Key → Nat) (m n : Nat) : Level R s m n [] := by
  refine ⟨ForkBoard.unit,fun _ => 0,[],[()],?_,?_,?_⟩
  · exact ⟨by simp,by simp,fun _ => List.nodup_nil,List.nodup_cons.mpr ⟨List.not_mem_nil,List.nodup_nil⟩,by simp⟩
  · exact Nat.le_refl 1
  · simp

end Ternary.GroveRead
