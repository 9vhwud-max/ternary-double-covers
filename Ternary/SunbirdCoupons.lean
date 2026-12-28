import Ternary.SunbirdCentre

/-! Coupon and overlap test for the two marked sections. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The 12 front pairs and the 10 fully paired rears missing j. -/
def coupon (r J : Nat) :=
  if r=0 ∨ (r=3 ∧ J=0) then 1 else 0

def coupons (s t j : I) : Weight := fun x => coupon (back s t j x) (bit x j)

theorem plane22 (f : Frame L s u a b c t j) :
    cutFee L s u (coupons s t j)=22 := by
  simp only [coupons,cutFee,J_back f]
  exact f.cost (fun a b c _ j => coupon (a+b+c) j)

def fullHit (U V J r : Nat) :=
  if U=1 ∧ V=1 ∧ J=1 ∧ r=3 then 1 else 0

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 7200000 in
theorem overlap512 : ∀ S T J A B C U V W : Fin 2,
    U.val*Palmchat.ban A B C T J=0 → V.val*Palmchat.ban A B C S J=0 →
    let r := A.val+B.val+C.val
    U.val*coupon r J + V.val*coupon r J +
      U.val*(V.val*(W.val*Kestrel.mark r 1)) +
      2*(U.val*(V.val*(W.val*Kestrel.mark r 2))) + fullHit U V J r ≤
    prized S T J A B C + U.val*V.val := by decide +kernel

end Ternary.Sunbird
