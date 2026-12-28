import Ternary.PartridgeReserve

/-! Two prices on all forty-eight admissible numerical signatures. -/
namespace Ternary.Firecrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Two independent prices. No position or equality of centres is assumed. -/
def checkOne (q r h k : Nat) :=
  121*2^k+1840*q+10*lowR k r+920*reserve k r+7*mix q r+
    760*seen 1 r h+1488*seen 2 r h+1840*seen 3 r h ≤ 824+1888*cap6 k

def checkTwo (q r h k : Nat) :=
  144*q+2*lowR k r+72*reserve k r+3*mix q r+84*twice 1 r h+
    40*seen 2 r h+8*twice 2 r h+144*seen 3 r h ≤ 360+9*2^k+68*seen 1 r h

set_option synthInstance.maxSize 8192 in
theorem all48 : ∀ q r h : Fin 4, contactOK q r h →
    checkOne q r h (q.val+r.val) ∧ checkTwo q r h (q.val+r.val) := by
  unfold contactOK checkOne checkTwo
  decide +kernel

theorem per_occurrence (D : Nest) {x : Box 6} (p : x∈D.L) :
    checkOne (D.q x) (D.r x) (D.hits x) (pairs x) ∧
    checkTwo (D.q x) (D.r x) (D.hits x) (pairs x) := by
  obtain ⟨a,b,c⟩ := D.ranges x
  rw [← D.mass x]
  exact all48 ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩ (D.admissible p)

end Ternary.Firecrest
