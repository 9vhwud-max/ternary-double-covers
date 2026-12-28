import Ternary.ChiffchaffTwo

/-! The two repeated colours have complementary row counts. -/
namespace Ternary.Chiffchaff
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y : Letter}

theorem row_total (h : Double L) (d : Band L s t j α) (e : Six s t j a b c)
    (p : total L (ink a b l r)=2) :
    sum3 (fun k => strip L s t α k (ink a b l r))=4 := by
  have g (x) (_ : x∈L) (q : ink a b l r x≠0) : bit x t=1 :=
    (full_axes e (ink_data q).2.1).2.1
  rw [twice_cut g,(reserve_alpha h d e l r).2 p]

theorem row_split (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z)
    (p : total L (ink a b l r)=2) (q : total L (ink a b w z)=2)
    (vk : v≠k) (vo : v≠o) (ko : k≠o) :
    strip L s t α v (ink a b l r)=1 ∧
    strip L s t α k (ink a b l r)+strip L s t α o (ink a b l r)=3 ∧
    strip L s t α k (ink a b l r)+strip L s t α k (ink a b w z)=3 := by
  have p₁ := row_total h d e p
  have q₁ := row_total h d e q
  rw [Sora.perm3 _ vk.symm vo.symm ko] at p₁ q₁
  have := reserve_t h f e α l r
  have := reserve_t h f e α w z
  have := duo_row h d f e n α k
  have := duo_row h d f e n α o
  omega

theorem row_three (h : Double L) (d : Band L s t j α) (f : Slot L true t j s v)
    (e : Six s t j a b c) (n : l≠w ∨ r≠z)
    (p : total L (ink a b l r)=2) (q : total L (ink a b w z)=2)
    (vk : v≠k) :
    strip L s t α k (ink a b l r)+strip L s t α k (ink a b w z)=3 := by
  obtain ⟨o,vo,ko⟩ := third_letter v k
  exact (row_split h d f e n p q vk vo ko).2.2

theorem row_ink (e : Six s t j a b c) (u k l r : Letter) :
    sum3 (fun i => cell L s t j u k i (ink a b l r))=2*strip L s t u k (ink a b l r) :=
  twice_strip (fun _ _ g => (full_axes e (ink_data g).2.1).2.2.1) s t u k

end Ternary.Chiffchaff
