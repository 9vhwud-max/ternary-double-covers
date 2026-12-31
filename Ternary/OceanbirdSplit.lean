import Ternary.FieldthrushExchange

/-! Splitting all one-pair boxes of one binary partition. -/
namespace Ternary.Oceanbird
open Cycle Lift
set_option maxHeartbeats 6820000
set_option maxRecDepth 6826

open Rustywing Amberwing Waterdove Coppersong Fieldthrush
variable {d : Nat} {b : Tile}

def marked (d : Nat) := spike (.omitOne 0) d
def divided (d : Nat) := spike (.one 1) d ++ spike (.one 2) d

theorem tag_of_orbit (v : Orbit (.omitOne 0) d b) : Uniform 0 d b := by
  obtain ⟨e,l,r⟩ := v
  have q := census b
  unfold rank tri ones pairs at q
  refine ⟨e,?_⟩
  intro s k
  have p := List.count_pos_iff.mpr k
  cases s with
  | one i | omitOne i =>
    change i=0
    rcases hues i with rfl|rfl|rfl <;> first | rfl | omega

theorem available (d : Nat) (b : Tile) :
    (rows (marked d)).count b ≤ (rows (doubled 0 0 d)).count b := by
  rw [marked,orbit (by decide),doubled,count_add]
  split
  · rename_i e
    rw [once (tag_of_orbit e)]
    decide
  exact Nat.zero_le _

theorem second (d : Nat) : ∃ L : List (Box d),
    Double L ∧ Symmetric (rows L) ∧ L.length=2*2^d+d := by
  have a : Symmetric (rows (marked d)) := permuted (by decide) d
  have c : Symmetric (rows (divided d)) :=
    invariant_add (permuted (by decide) d) (permuted (by decide) d)
  have u : ∀ x, tally (marked d) x=tally (divided d) x := by
    intro x
    rw [divided,count_join]
    exact bisect d x
  obtain ⟨L,p,q,e⟩ := exchange a (invariant_two 0 0 d) c (cover_two 0 0 d) (available d) u
  rw [marked,Coppersong.size,divided,List.length_append,Coppersong.size,Coppersong.size,size_two] at e
  exact ⟨L,p,q,by omega⟩

end Ternary.Oceanbird
