import Ternary.StripeheadReserve

/-! Using an extra copy of each centre to start its continuation. -/
namespace Ternary.Wrenlet
open Cycle Lift
set_option maxHeartbeats 6440000
set_option maxRecDepth 6446

open Maskedowl Queenbird Stripehead
variable {d h r b : Nat}

def gain (P : Pack d) (x : P.Key) := 1+P.score x

def total (P : Pack d) (X : List P.Key) := (X.map (gain P)).sum

theorem step_sum (P : Pack d) (x : P.Key) (X : List P.Key) :
    total P (x::X) = gain P x + total P X := rfl

/-- Charge one extra occurrence to each selected centre. -/
def Done (P : Pack d) (C : List P.Key) : Prop :=
  ∃ S M : List (Box d), S.length = C.length+total P C ∧
    M.length+total P C = (C.flatMap (full P)).length ∧
    ∀ x, tally S x + 2*tally M x =
      2*tally ((C.flatMap (full P)).map P.box) x

theorem make {P : Pack d} (v : Valid P) {C : List P.Key}
    (i : ∀ a ∈ C, a ∈ P.keys) : Done P C := by
  induction C with
  | nil => exact ⟨[],[],rfl,rfl,fun _ => rfl⟩
  | cons a C ih =>
    obtain ⟨U,Z,k,l,o⟩ := ih (fun x h => i x (List.mem_cons_of_mem _ h))
    obtain ⟨S,M,b,c,f⟩ := v.continuation a (i a (by simp))
    refine ⟨P.box a :: (S++U),M++Z,?_,?_,?_⟩
    · rw [List.length_cons,List.length_append,List.length_cons,step_sum,gain]
      omega
    · rw [List.length_append,List.flatMap_cons,List.length_append,step_sum,gain]
      rw [List.length_map] at c
      unfold full at *
      rw [List.length_cons]
      omega
    intro x
    have m := o x
    have n := f x
    rw [List.flatMap_cons,List.map_append,count_join,count_join]
    change hit (P.box a) x + tally (S++U) x + _ =
      2*((hit (P.box a) x + tally ((P.extras a).map P.box) x) + _)
    rw [count_join]
    omega

end Ternary.Wrenlet
