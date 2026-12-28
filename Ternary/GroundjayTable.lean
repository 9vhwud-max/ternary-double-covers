import Ternary.GroundjayRates

/-! Every admissible parent in the exchange has cost at most 306. -/
namespace Ternary.Groundjay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
/-- Charges indexed by the support table, in A,A,centre,J,J order. -/
def swapPrice (A B C T J : Nat) :=
  if A+B=0 then (if C=1 then 84 else 94)
  else if C=0 then 72 else if T+J=0 then 92 else if T+J=1 then 70 else 0

def boxCost (A B C T J U V Y r k : Nat) :=
  24*pointLine k + U*swapPrice A B C T J+V*swapPrice T J C A B+
  6*(Y*high5 r)+70*(A+B+T+J)+26*C+4*((1+C)*low5 (k-C))+
  3*(twicePL k A T+twicePL k A J+twicePL k B T+twicePL k B J)

set_option synthInstance.maxSize 8192 in
theorem finite :
    ∀ (A B C T J U V Y : Fin 2), Palmchat.valid A B C T J U V Y →
    V.val*ban T J C A B=0 →
    boxCost A B C T J U V Y (Palmchat.rank A B C T J)
      (Palmchat.rank A B C T J+(U.val+V.val+Y.val-1)) ≤306 := by
  unfold Palmchat.valid
  decide +kernel

end Ternary.Groundjay
