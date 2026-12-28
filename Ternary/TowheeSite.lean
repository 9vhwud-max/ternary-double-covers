import Ternary.TowheePayment

/-! Each unmarked row contains a cell with only the two identical rear masks. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem actual_clash (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) {k : Letter} (n : k≠v) :
    ∃ l r, 2≤strip L s t α k (ink a b l r) := by
  apply Classical.byContradiction
  intro p
  have z (l r : Letter) : clash L s t a b α k l r=0 := by
    have g : ¬ 2≤strip L s t α k (ink a b l r) := fun y => p ⟨l,r,y⟩
    simp [clash,g]
  have := each_row h m d f e n
  simp [Kestrel.surface,sum3,z] at this

/-- On either unmarked row some cell has only two high occurrences;
they are both rank six and agree on the three rear sides. -/
theorem double_site (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) {k : Letter} (n : k≠v) :
    ∃ l r w, cell L s t j α k w (ink a b l r)=2 ∧
      Kestrel.count L s t j 3 α k w=2 := by
  obtain ⟨l,r,y⟩ := actual_clash h m d f e n
  have g (x) (_ : x∈L) (p : ink a b l r x≠0) : bit x j=1 :=
    (full_axes e (ink_data p).2.1).2.2.1
  obtain ⟨w,z⟩ : ∃ w, 2≤cell L s t j α k w (ink a b l r) := by
    apply Classical.byContradiction
    intro no
    have le (w : Letter) : cell L s t j α k w (ink a b l r)≤1 := by
      have : ¬ 2≤cell L s t j α k w (ink a b l r) := fun i => no ⟨w,i⟩
      omega
    have q := sum_bound (g:=fun _ => 1) le
    rw [twice_strip g] at q
    simp only [sum3] at q
    omega
  have p : cell L s t j α k w (ink a b l r) ≤
      Kestrel.count L s t j 3 α k w := by
    apply cell_le
    intro x _ _ _ _
    by_cases i : ink a b l r x=0
    · simp [i]
    have k := ink_data i
    simp [k.1,rk,Kestrel.mark,(full_axes e k.2.1).2.2.2]
  have := colour_price h d f e l r α k w
  exact ⟨l,r,w,by omega,by omega⟩

end Ternary.Towhee
