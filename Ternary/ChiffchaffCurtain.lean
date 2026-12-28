import Ternary.ChiffchaffSplit

/-! The two colours alone meet every outside cell twice in total. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

theorem covered (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z)
    (p : total L (ink a b l r)=2) (q : total L (ink a b w z)=2)
    (vk : v≠k) (y : Letter) :
    cell L s t j α k y (ink a b l r)+cell L s t j α k y (ink a b w z)=2 := by
  apply sum_eq_cap (g:=fun _ => 2) (duo h d f e n α k)
  rw [Kestrel.sum_plus,row_ink e,row_ink e]
  have := row_three h d f e n p q vk
  simp only [sum3]
  omega

theorem in_strip (L : List (Box 6)) (F : Weight) (s t j : I) (u v w : Letter) :
    cell L s t j u v w F≤strip L s t u v F := by
  apply total_le; intro x _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  rcases hit_cases x j w with n|n <;> simp [n]

theorem in_column (L : List (Box 6)) (F : Weight) (s t j : I) (u v w : Letter) :
    cell L s t j u v w F≤strip L s j u w F := by
  apply total_le; intro x _
  apply Nat.mul_le_mul_left
  rcases hit_cases x t v with n|n <;> simp [n]

theorem column_ink (e : Six s t j a b c) (u y l r : Letter) :
    sum3 (fun k => cell L s t j u k y (ink a b l r))=2*strip L s j u y (ink a b l r) := by
  have g (x) (_ : x∈L) (p : ink a b l r x≠0) : bit x t=1 :=
    (full_axes e (ink_data p).2.1).2.1
  rw [← twice_strip g]
  apply congrArg sum3; funext k
  apply congrArg (total L); funext x
  rw [Nat.mul_left_comm (ht x t k)]

theorem duo_column (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z) (u y : Letter) :
    strip L s j u y (ink a b l r)+strip L s j u y (ink a b w z)≤3 := by
  have p := sum_bound (g:=fun _ => 2) (fun k => duo h d f e n u k y)
  rw [Kestrel.sum_plus,column_ink e,column_ink e] at p
  simp only [sum3] at p
  omega

end Ternary.Chiffchaff
