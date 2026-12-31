import Ternary.FieldthrushRemainder

/-! An invariant replacement of equal pointwise multiplicity. -/
namespace Ternary.Fieldthrush
open Cycle Lift
set_option maxHeartbeats 6810000
set_option maxRecDepth 6816

open Rustywing Emutail
variable {d : Nat}

theorem exchange {A B C : List (Box d)}
    (a : Symmetric (rows A)) (b : Symmetric (rows B)) (c : Symmetric (rows C))
    (p : Double B) (u : ∀ t, (rows A).count t ≤ (rows B).count t)
    (q : ∀ x, tally A x=tally C x) :
    ∃ L : List (Box d), Double L ∧ Symmetric (rows L) ∧ L.length+A.length=B.length+C.length := by
  obtain ⟨R,v⟩ := remainder A B u
  have s : Symmetric (rows R) := by
    intro x y h
    have k := v x
    rw [b x y h,a x y h] at k
    have l := v y
    omega
  have f : (rows (A++R)).Perm (rows B) := by
    apply Finchlet.by_count
    intro t
    rw [count_add,v]
  refine ⟨C++R,?_,invariant_add c s,?_⟩
  · intro x
    rw [count_join,←q x,←count_join,same_tally f,p x]
  have g := f.length_eq
  rw [count_rows,count_rows,List.length_append] at g
  rw [List.length_append]
  omega

end Ternary.Fieldthrush
