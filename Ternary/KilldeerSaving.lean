import Ternary.KilldeerReverse

/-! Three saturated stripes cost at least six unseen boxes. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem not_full (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (n : u≠α) (k : weak L s t j u v w=1)
    (e : Six s t j a b c) : total L (core s t j)≤17 := by
  have p := squeeze h m d f n k e
  have g := core_bound h d f e
  by_cases y : total L (core s t j)=18
  · rw [split_core e] at y
    have z : sum3 (fun l => total L (stripe s t j a l))=sum3 (fun _ => 6) := y
    have q (l : Letter) : 4≤cutFee L a l (away s t j v) := by
      obtain ⟨r,z',i⟩ := shared_core h d f e l
      exact stripe_pay h e i (sum_eq_cap (common_z h d f e) z l) v
    have a₁ : 12≤sum3 (fun l => cutFee L a l (away s t j v)) :=
      sum_bound (f:=fun _ => 4) q
    have b : sum3 (fun l => cutFee L a l (away s t j v))≤
        2*total L (away s t j v) := by
      unfold cutFee
      rw [Sora.sum3tot,← total_scale]
      apply total_le
      intro x _
      change sum3 (fun l => ht x a l * away s t j v x) ≤ _
      rw [Kestrel.sum_right,hit_sum]
      exact Nat.mul_le_mul_right _ (by have := bits x a; omega)
    omega
  omega

end Ternary.Killdeer
