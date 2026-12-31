import Ternary.ForkCutExtract

/-! Extract one chosen product from a rectangle of resources. -/
namespace Ternary.ForkCut
open Cycle Lift
set_option maxHeartbeats 9220000
set_option maxRecDepth 9226

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
theorem both {L : List (Box t)} {R : List (Box r)} {a : Box t} {b : Box r}
    (p : Extract L a) (q : Extract R b) : Extract (prod L R) (glue a b) := by
  obtain ⟨U,m,h⟩ := p
  obtain ⟨V,n,k⟩ := q
  refine ⟨prod U R++prod [a] V,?_,?_⟩
  · rw [List.length_append,ForkBoard.size,ForkBoard.size,ForkBoard.size,
      ←m,←n,List.length_singleton,Nat.add_mul 1 U.length]
    simp only [Nat.one_mul]
    omega
  intro x
  rw [count_join,ForkBoard.amount,ForkBoard.amount,ForkBoard.amount,glue_hit,
    Greyshrike.tally_one,h,Nat.add_mul,Nat.add_comm]
  rw [k]
  simp only [Nat.mul_add]
  omega

end Ternary.ForkCut
