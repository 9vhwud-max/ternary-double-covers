import Ternary.DryadHistogram

/-! Noncanonical hits at tricolour profiles. -/
namespace Ternary.Dryad
open Cycle Lift
set_option maxHeartbeats 6640000
set_option maxRecDepth 6646

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

theorem many (v : inc b x=1) (r : rank b ≤ 1) (i : Hue) :
    x.count i ≤ ones b i + 1 := by
  have q := tally_counts v
  have j := (bounds v 0).1
  have k := (bounds v 1).1
  have l := (bounds v 2).1
  rcases hues i with rfl|rfl|rfl <;> omega

theorem mono (n : 3 ≤ d) {a : Hue} (v : inc b (List.replicate d a) = 1)
    (u : Shape b) : Canonical b := by
  rcases u with q|⟨r,m⟩
  · exact q
  have t := many v r a
  simp at t
  refine ⟨a,?_⟩
  intro s k
  cases s with
  | one i =>
    have l : 0 < ones b i := List.count_pos_iff.mpr k
    have z := (bounds v i).1
    change i=a
    by_cases p : i=a
    · exact p
    have f : i ∉ List.replicate d a := fun h => p (List.mem_replicate.mp h).2
    rw [List.count_eq_zero_of_not_mem f] at z
    omega
  | omitOne i =>
    have l : 0 < pairs b i := List.count_pos_iff.mpr k
    change i=a
    by_cases p : i=a
    · exact p
    have z := m i l a (Ne.symm p)
    omega

def Rich (i j k : Nat) :=
  (0<i ∧ 0<j ∧ 0<k) ∧ (2≤i ∨ 2≤j) ∧ (2≤i ∨ 2≤k) ∧ (2≤j ∨ 2≤k)

theorem rich (v : inc b x = 1) (n : Narrow b)
    (u : Rich (x.count 0) (x.count 1) (x.count 2)) : Special b := by
  have e := tally_counts v
  have j := (bounds v 0).1
  have k := (bounds v 1).1
  have l := (bounds v 2).1
  obtain ⟨r,m⟩ := n
  unfold Special
  unfold Rich at u
  unfold rank tri at e r
  by_cases a : 0 < pairs b 0
  · have w := m _ a 1 (by decide)
    have f := m _ a 2 (by decide)
    omega
  by_cases c : 0 < pairs b 1
  · have w := m _ c 0 (by decide)
    have f := m _ c 2 (by decide)
    omega
  by_cases g : 0 < pairs b 2
  · have w := m _ g 0 (by decide)
    have f := m _ g 1 (by decide)
    omega
  omega

end Ternary.Dryad
