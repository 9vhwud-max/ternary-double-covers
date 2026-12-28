import Ternary.GrouseFlags

/-! Two planes of a full direction must meet above rank three if the parent degree is large. -/
namespace Ternary.Grouse
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}


theorem split_hits (x : Box 6) (s : I) (e : u≠v) :
    ht x s u + ht x s v ≤ 1+bit x s ∧
    (bit x s=1 → ht x s u=1 ∨ ht x s v=1) := by
  have z := hit_sum x s
  unfold sum3 at z
  have := hit_cases x s 0; have := hit_cases x s 1; have := hit_cases x s 2
  rcases three_letters u with rfl|rfl|rfl <;> rcases three_letters v with rfl|rfl|rfl <;>
    first | contradiction | omega

/-- More than four paired rank-four boxes force a common parent
for every two distinct minimum planes. -/
theorem common_four (h : Double L) (d : Violet.Full L s)
    (r : 5≤nPair L s 4) (e : u≠v) :
    ∃ x ∈ L, pairs x=4 ∧ bit x s=1 ∧ ht x s u=1 ∧ ht x s v=1 := by
  classical
  apply Classical.byContradiction
  intro no
  have y : C (restrictList L s u) 3 + C (restrictList L s v) 3 ≤
      nGap L s 3+nPair L s 4 := by
    rw [letter_total,letter_total,show (3:Nat)+1=4 from rfl]
    unfold nGap nPair
    rw [← total_plus,← total_plus]
    apply total_le
    intro x p
    have a := (split_hits x s e).1
    have b := hit_cases x s u; have c := hit_cases x s v
    have f : ¬(pairs x=4 ∧ bit x s=1 ∧ ht x s u=1 ∧ ht x s v=1) :=
      fun q => no ⟨x,p,q⟩
    rw [← Nat.add_mul]
    unfold Chough.gap Chough.bar
    split <;> split <;> simp <;> omega
  have := (listed h (d u)).2.2
  have := (listed h (d v)).2.2
  have w : nGap L s 3+2*nPair L s 4=12 := notches h d 3
  omega

end Ternary.Grouse
