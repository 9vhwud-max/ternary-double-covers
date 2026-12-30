import Ternary.WrenletGrowth

/-! Producing an actual mixed cover and attaching an arbitrary double cover. -/
namespace Ternary.Wrenlet
open Cycle Lift
set_option maxHeartbeats 6440000
set_option maxRecDepth 6446

open Maskedowl Queenbird Stripehead
variable {d h r b : Nat}

/-- An actual mixed cover with a specified order of the two lists. -/
def Built (d r b : Nat) : Prop :=
  ∃ S M : List (Box d), S.length = b+r ∧ M.length+r = 2^d ∧
    ∀ x, tally S x + 2*tally M x = 2

theorem pack {P : Pack d} (v : Valid P) (w : safe P h)
    {C : List P.Key} (n : C.Nodup) (m : monochrome P h C)
    (u : ∀ a∈C, a∈P.keys) : Built d (total P C) C.length := by
  obtain ⟨R,e,f⟩ := leftover v w n m u
  obtain ⟨S,M,j,k,o⟩ := make v u
  refine ⟨S,M++R.map P.box,j,?_,?_⟩
  · rw [List.length_append,List.length_map]; omega
  intro x
  have a := o x
  have b := f x
  rw [count_join]
  omega

theorem upper_gain (u : Built d r b) : r ≤ 2^d := by
  obtain ⟨_,_,_,k,_⟩ := u
  omega

theorem extend_cover {n m : Nat} (u : Built d r b) (a : Realized n m) :
    ∃ c : Nat, c+r = 2^d ∧ Realized (n+d) ((b+r)*2^n+c*m) := by
  obtain ⟨S,M,j,k,o⟩ := u
  obtain ⟨L,h,e⟩ := a
  refine ⟨M.length,k,tensor S (partition n) ++ tensor M L,?_,?_⟩
  · intro x
    rw [count_join,count_tensor,count_tensor,(partition_spec n).2,h,
        Nat.mul_one,Nat.mul_comm _ 2,o]
  · rw [List.length_append,len_tensor,len_tensor,(partition_spec n).1,j,e]

theorem update {n e : Nat} (u : Built d r b) (a : Realized n (2^n+e)) :
    ∃ c : Nat, c+r = 2^d ∧ Realized (n+d) (2^(n+d)+(c*e+b*2^n)) := by
  obtain ⟨c,k,z⟩ := extend_cover u a
  refine ⟨c,k,?_⟩
  rw [Nat.pow_add,←k]
  rw [show 2^n*(c+r)+(c*e+b*2^n) = (b+r)*2^n+c*(2^n+e) by grind]
  exact z

end Ternary.Wrenlet
