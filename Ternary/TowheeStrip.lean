import Ternary.TowheeWord

/-! Twice through each projection on a paired axis. -/
namespace Ternary.Towhee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- Incidences on the common row of two specified letters. -/
def strip (L : List (Box 6)) (s t : I) (u v : Letter) (f : Weight) :=
  total L (fun x => ht x s u*(ht x t v*f x))

theorem across_strip (L : List (Box 6)) (s t : I) (u v : Letter) (f : Weight) :
    strip L s t u v f=strip L t s v u f := by
  unfold strip; apply congrArg (total L); funext x; rw [Nat.mul_left_comm]

theorem strip_le (L : List (Box 6)) (s t : I) (u v : Letter) (f : Weight) :
    strip L s t u v f≤cutFee L s u f := by
  apply total_le; intro x _
  apply Nat.mul_le_mul_left
  rcases hit_cases x t v with z|z <;> simp [z]

theorem cut_le_total (L : List (Box 6)) (s : I) (u : Letter) (f : Weight) :
    cutFee L s u f≤total L f := by
  apply total_le; intro x _
  change ht x s u * _ ≤ _
  rcases hit_cases x s u with z|z <;> simp [z]

theorem twice_total {F : Weight} (q : ∀ x∈L, F x≠0 → bit x s=1) :
    sum3 (fun u => cutFee L s u F)=2*total L F := by
  unfold cutFee; rw [Sora.sum3tot,← total_scale]
  apply Sora.same; intro x p
  change sum3 (fun w => ht x s w*F x)=_
  rw [Kestrel.sum_right,hit_sum]
  by_cases k : F x=0
  · simp [k]
  rw [q x p k]

theorem twice_cut {F : Weight} (q : ∀ x∈L, F x≠0 → bit x t=1)
    (s : I) (u : Letter) :
    sum3 (fun v => strip L s t u v F)=2*cutFee L s u F := by
  unfold strip cutFee; rw [Sora.sum3tot,← total_scale]
  apply Sora.same; intro x p
  rw [Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
  change _=2*(ht x s u*_)
  by_cases k : F x=0
  · simp [k]
  rw [q x p k,Nat.mul_left_comm]

theorem twice_strip {F : Weight} (q : ∀ x∈L, F x≠0 → bit x j=1)
    (s t : I) (u v : Letter) :
    sum3 (fun w => cell L s t j u v w F)=2*strip L s t u v F := by
  unfold Kestrel.cell strip; rw [Sora.sum3tot,← total_scale]
  apply Sora.same; intro x p
  rw [Kestrel.sum_mul,Kestrel.sum_mul,Kestrel.sum_right,hit_sum]
  by_cases k : F x=0
  · simp [k]
  rw [q x p k, Nat.mul_left_comm (ht x t v) (1+1),Nat.mul_left_comm (ht x s u) (1+1)]

end Ternary.Towhee
