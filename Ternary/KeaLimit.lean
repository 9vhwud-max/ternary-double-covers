import Ternary.KeaExample

/-! A balanced six-list with arbitrarily many tricoloured columns. -/
namespace Ternary.Kea
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def row (v : Fin 3) : (d : Nat) → Box d
  | 0 => ()
  | d+1 => (.omitOne v,row v d)

def six (d : Nat) := [row 0 d,row 0 d,row 1 d,row 1 d,row 2 d,row 2 d]

theorem read_row (v : Fin 3) (j : Fin d) : axis (row v d) j=.omitOne v := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih j

theorem limit (d : Nat) : (six d).length=6 ∧ FlareCut.Balanced (six d) ∧ ∀ j, Tri (six d) j := by
  refine ⟨rfl,?_,?_⟩
  · intro x
    unfold six
    simp only [Goldcrest.tally_head,show tally ([] : List (Box d)) x=0 from rfl]
    omega
  intro j v
  have h : (v=0 ∨ v=1 ∨ v=2) := (by decide : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2) v
  refine ⟨row v d,?_,read_row v j⟩
  rcases h with rfl|rfl|rfl <;> simp [six]

end Ternary.Kea
