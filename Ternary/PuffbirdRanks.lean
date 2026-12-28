import Ternary.PuffbirdDemand
import Ternary.TanagerPairs

/-! The global low-rank bound and two independent letter-section floors. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem global_low (h : Double L) : 198≤basePay L := by
  have p : Tanager.edgeFee L=basePay L := by
    simp only [Tanager.edgeFee,C,basePay,← total_scale,← total_plus]
    apply Sora.same; intro x _
    unfold basic; grind
  rw [← p]
  exact (Tanager.edge6 h).2.1

theorem local_low (h : Double L) (s : I) (u : Letter) :
    6≤cutFee L s u (fun x => pointLine (pairs x-bit x s)) := by
  have a₀ := Hazel.base_price (restrict_double h s u)
  apply Nat.le_trans a₀
  apply Nat.le_of_eq
  unfold C
  rw [← total_scale,← total_scale,← total_plus,restrict_total]
  apply Sora.same; intro x _
  have z : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  simp only [z,Nat.add_sub_cancel]
  apply congrArg (fun n => (axis x s).hit u*n)
  unfold pointLine; grind

theorem off_low (h : Double L) (s : I) (u : Letter) : 12≤offPrice L s u := by
  obtain ⟨v,w,g,k,n⟩ := Sora.other u
  unfold offPrice
  rw [rest_total L s g k n]
  exact Nat.add_le_add (local_low h s v) (local_low h s w)

end Ternary.Puffbird
