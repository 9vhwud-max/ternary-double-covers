import Ternary.WaterdoveOptimum

/-! A noncanonical occurrence meets the three faces at most once. -/
namespace Ternary.Chinwing
open Cycle Lift
set_option maxHeartbeats 6730000
set_option maxRecDepth 6736

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

instance (b : Tile) : Decidable (Canonical b) := by
  unfold Canonical
  infer_instance

def irregular (b : Tile) : Nat := if Canonical b then 0 else 1

theorem small (v : Narrow b) (t : 5 ≤ b.length) (a : Hue)
    (p : 0 < pairs b a) : 0 < ones b a := by
  obtain ⟨m,w⟩ := v
  have j := w a p
  have n := census b
  unfold tri at n
  rcases hues a with rfl|rfl|rfl
  · have k := j 1 (by decide)
    have l := j 2 (by decide)
    omega
  · have k := j 0 (by decide)
    have l := j 2 (by decide)
    omega
  · have k := j 0 (by decide)
    have l := j 1 (by decide)
    omega

theorem by_ones (v : Narrow b) (t : 5 ≤ b.length) (a : Hue)
    (p : ∀ i, 0 < ones b i → i=a) : Canonical b := by
  refine ⟨a,?_⟩
  intro s k
  cases s with
  | one i => exact p i (List.count_pos_iff.mpr k)
  | omitOne i => exact p i (small v t i (List.count_pos_iff.mpr k))

theorem cap (v : Narrow b) (t : 5 ≤ b.length) (a : Hue) :
    product (edge a) b ≤ 1 ∧ (0 < ones b a → product (edge a) b = 0) := by
  rw [face]
  by_cases q : 0 < ones b a
  · rw [ite_eq_right (Nat.ne_of_gt q)]
    omega
  have g : pairs b a = 0 := by
    by_cases k : 0 < pairs b a
    · exact (q (small v t a k)).elim
    omega
  rw [ite_eq_left (by omega : ones b a=0),g]
  simp [q]

theorem strict (v : Shape b) (t : 5 ≤ b.length) (n : ¬Canonical b) :
    faces b ≤ 1 := by
  have r := v.resolve_left n
  have k := cap r t 0
  have l := cap r t 1
  have w := cap r t 2
  simp only [faces,tri]
  by_cases p : 0 < ones b 0
  · by_cases q : 0 < ones b 1
    · omega
    by_cases g : 0 < ones b 2
    · omega
    apply (n (by_ones r t 0 ?_)).elim
    intro i h
    rcases hues i with rfl|rfl|rfl <;> first | rfl | omega
  by_cases q : 0 < ones b 1
  · by_cases g : 0 < ones b 2
    · omega
    apply (n (by_ones r t 1 ?_)).elim
    intro i h
    rcases hues i with rfl|rfl|rfl <;> first | rfl | omega
  apply (n (by_ones r t 2 ?_)).elim
  intro i h
  rcases hues i with rfl|rfl|rfl <;> first | rfl | omega

end Ternary.Chinwing
