import Ternary.KilldeerSingles

/-! Seventeen singleton sides are unavailable at a crossing. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Count the all-singleton fronts missing the indicated minimum plane. -/
def away (s t j : I) (v : Letter) (x : Box 6) :=
  small s t j x * (1-ht x t v)

theorem reserve (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) :
    total L (leak s t j)+total L (away s t j v) ≤ 15 := by
  have r : total L (leak s t j)+total L (away s t j v)+cutFee L t v (free s) ≤
      total L (free s) := by
    unfold cutFee
    rw [← total_plus,← total_plus]
    apply total_le
    intro x p
    change leak s t j x+away s t j v x+ht x t v * free s x ≤ free s x
    by_cases q : leak s t j x=0
    · rcases hit_cases x t v with a|a
      · simp only [q,a,Nat.zero_mul,Nat.add_zero,Nat.zero_add,away,Nat.sub_zero,Nat.mul_one]
        unfold small free front Kestrel.mark
        split <;> omega
      simp [q,away,a]
    obtain ⟨i,k,_,z⟩ := unselected d f p q
    have w : front s t j x≠0 := by unfold front; omega
    simp [away,free,i,small,Kestrel.mark,w,z,leak]
    split <;> omega
  rw [single f] at r
  have := free_cap h m s
  omega

theorem missed (h : Double L) (d : Slot L true s t j u) (f : Slot L true t j s v)
    (k : weak L s t j u v w=1) :
    7+total L (away s t j v) ≤ total L (small s t j) := by
  obtain ⟨_,y,z⟩ := alternative h d v w
  have e : cell L s t j u v w (live s t j)=7 := by
    unfold live
    rw [cell_add]
    unfold Kestrel.count at y z
    omega
  rw [← e]
  unfold Kestrel.cell
  rw [← total_plus]
  apply total_le
  intro x p
  rcases hit_cases x t v with b|b
  · simp [away,b]
  rcases hit_cases x s u with a|a
  · simp [a,b,away]
  rcases hit_cases x j w with c|c
  · simp [c,b,away]
  have m := (J_shape d p a).2
  have n := (J_shape f p b).2
  rw [← back_rot s t j] at n
  simp only [a,b,c,away,Nat.one_mul,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  unfold live small rk Kestrel.mark front
  split <;> split <;> split <;> omega

theorem squeeze (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (n : u≠α) (k : weak L s t j u v w=1)
    (e : Six s t j a b c) :
    13+total L (away s t j v)≤total L (core s t j) ∧ total L (away s t j v)≤5 := by
  have := demand h m d e
  have := reserve h m d f
  have := missed h (d u n) f k
  have := core_bound h d f e
  omega

end Ternary.Killdeer
