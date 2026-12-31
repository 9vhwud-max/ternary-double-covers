import Ternary.CloudwingDistinct

/-! Corner frequencies with at most one point corner. -/
namespace Ternary.Blossomwing
open Cycle Lift
set_option maxHeartbeats 6660000
set_option maxRecDepth 6666

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing
variable {d : Nat} {L : List Tile} {x : Pt}

/-- An invariant cover with at most one monochromatic point box. -/
structure LowCorners (d : Nat) (L : List Tile) : Prop where
  dim : 5 ≤ d
  cover : Exact d L
  sym : Symmetric L
  few : (L.map (pureCost d)).sum ≤ 1

theorem bounds (t : 5 ≤ d) (h : Exact d L) (s : Symmetric L) (j : L.length < 2*2^d) :
    (L.map (pureCost d)).sum ≤ 1 ∧ 2*(L.map specialCost).sum < 2^d := by
  have u := simple_balance (by omega) h (fun _ k => simple (shape t h s k))
  constructor
  · by_cases r : 2 ≤ (L.map (pureCost d)).sum
    · have k := Nat.mul_le_mul_left (2^d) r
      omega
    omega
  omega

theorem pure_freq (L : List Tile) (d : Nat) :
    (L.map (pureCost d)).sum = tri (fun a => freq d L a d) := by
  unfold pureCost
  rw [tri_sum L (spot d)]
  simp only [freq,stem,Nat.sub_self,List.replicate_zero,List.append_nil]
  apply congrArg tri
  funext i
  exact eq_sum L (List.replicate d (.one i))

theorem corner_score (v : LowCorners d L) (a : Hue) :
    score d L (List.replicate d a) = 2 := by
  have t := v.dim
  exact saturated (by omega) v.cover v.sym (by simp)
    (fun _ k w => mono (by omega) w (shape t v.cover v.sym k))

theorem replicate_count (a i : Hue) (d : Nat) :
    (List.replicate d a).count i = if a=i then d else 0 := by
  split
  · subst i; simp
  · rename_i x
    apply List.count_eq_zero_of_not_mem
    exact fun h => x (List.mem_replicate.mp h).2.symm

theorem end_frequencies (v : LowCorners d L) :
    (∀ a, freq d L a 0 = 1) ∧ (∀ a, freq d L a d = 0) := by
  have j := v.few
  rw [pure_freq] at j
  have x := corner_score v 0
  have y := corner_score v 1
  have z := corner_score v 2
  simp [score,tri,replicate_count] at j x y z
  constructor <;> intro a <;> rcases hues a with rfl|rfl|rfl <;> omega

end Ternary.Blossomwing
