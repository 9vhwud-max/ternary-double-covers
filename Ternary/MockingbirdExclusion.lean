import Ternary.MockingbirdCertificate

/-! The smallest possible left side is eight too large. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A common hole alone already overspends by eight, without
any marked plane on the third axis. -/
theorem no_shared (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (n : u≠α) (e : Six s t j a b c) :
    weak L s t j u v w≠1 := by
  intro k
  have := sum_bill h d e
  have := shared_limit h m d f n k e
  have := pay_six h d f n k
  have := pay_low h (d u n) f k
  have := pay_points h d f n k
  have := bill_j h f e
  have := tight_front h m d e
  have := high_first f
  have := (floor753 h m).2
  have := (Goldfinch.mass m e).1
  have := Grouse.at_least h m s
  omega

end Ternary.Mockingbird
