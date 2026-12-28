import Ternary.TowheeCharge

/-! At most one repeated colour per row and none on the transverse mark. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem at_most_one {F : Letter → Letter → Nat}
    (m : ∀ l r, F l r≤1)
    (n : ∀ l r w z, l≠w ∨ r≠z → F l r=0 ∨ F w z=0) :
    Kestrel.surface F≤1 := by
  by_cases y : ∃ l r, F l r≠0
  · obtain ⟨l,r,k⟩ := y
    have p (w z : Letter) : F w z≤flag l w*flag r z := by
      by_cases q : l=w ∧ r=z
      · obtain ⟨rfl,rfl⟩ := q
        simpa [flag] using m l r
      rw [(n l r w z (by grind)).resolve_left k]
      omega
    apply Nat.le_trans (sum_bound fun w => sum_bound (p w))
    have g (i : Letter) : sum3 (flag i)=1 := by
      rcases three_letters i with rfl|rfl|rfl <;> decide
    simp only [Kestrel.sum_mul,g,Nat.mul_one,Nat.le_refl]
  have g (l r : Letter) : F l r=0 := by
    apply Classical.byContradiction; intro p; exact y ⟨l,r,p⟩
  simp [Kestrel.surface,sum3,g]

theorem one_row (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (k : Letter) :
    Kestrel.surface (clash L s t a b α k)≤1 := by
  apply at_most_one
  · intro l r; unfold clash; split <;> decide
  intro l r w z n
  have := duo_row h d f e n α k
  unfold clash
  split <;> split <;> omega

theorem free_row (h : Double L) (f : Slot L true t j s v)
    (e : Six s t j a b c) (α : Letter) :
    Kestrel.surface (clash L s t a b α v)=0 := by
  have p (l r : Letter) : clash L s t a b α v l r=0 := by
    have := reserve_t h f e α l r
    unfold clash
    split <;> omega
  simp only [Kestrel.surface,sum3,p,Nat.add_zero]

end Ternary.Towhee
