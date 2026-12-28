import Ternary.PuffbirdTable

/-! Counting the two letters complementary to one named letter. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

/-- The combined contribution of the two letters other than the specified one. -/
def rest (i : I) (u : Letter) (x : Box 6) := 1+bit x i-ht x i u

theorem two_letters (i : I) {u v w : Letter} (vu : v≠u) (wu : w≠u)
    (vw : v≠w) (x : Box 6) :
    rest i u x=ht x i v+ht x i w := by
  have a₀ := hit_sum x i
  rw [Sora.perm3 _ vu wu vw] at a₀
  unfold rest
  omega

theorem selected (x : Box 6) (q : 0<rest s α x) :
    ∃ u, u≠α ∧ ht x s u=1 := by
  obtain ⟨l,r,i,k,n⟩ := Sora.other α
  rw [two_letters s i k n] at q
  rcases hit_cases x s l with p|p
  · have := hit_cases x s r; exact ⟨r,k,by omega⟩
  exact ⟨l,i,p⟩

theorem rest_total (L : List (Box 6)) (i : I) {u v w : Letter} (vu : v≠u)
    (wu : w≠u) (vw : v≠w) (F : Weight) :
    total L (fun x => rest i u x*F x) = cutFee L i v F+cutFee L i w F := by
  unfold cutFee
  rw [← total_plus]
  apply Sora.same; intro x _
  rw [two_letters i vu wu vw,Nat.add_mul]
  rfl

end Ternary.Puffbird
