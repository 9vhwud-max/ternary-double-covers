import Ternary.CaracaraExclude

/-! Two simultaneous identities on the 64 possible supports. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Pure front boxes at ranks two and three. -/
def tile (k r : Nat) := if r=0 ∧ (k=2 ∨ k=3) then 1 else 0

def shelf (n k r : Nat) := if r=n ∧ (k=n ∨ k=n+1) then 1 else 0

def tag (n k : Nat) := if k=n then 1 else 0

def value (k : Nat) := 49*tag 0 k+34*tag 1 k+20*tag 2 k+8*tag 3 k

def lowR (A B C k : Nat) :=
  18*tag 0 k+12*tag 1 k+9*tag 2 k+
  8*(Caracara.has 1 A k+Caracara.has 1 B k+Caracara.has 1 C k)+
  5*(Caracara.has 2 A k+Caracara.has 2 B k+Caracara.has 2 C k)+
  6*(Caracara.has 3 A k+Caracara.has 3 B k+Caracara.has 3 C k)

def middle (S T J A k : Nat) := twicePL k S A+twicePL k T A+twicePL k J A

def hot1 (k r : Nat) :=
  763*tag 0 k+366*tag 1 k+72*tag 2 k+68*(if k=2 ∧ r=1 then 1 else 0)+
  64*(if k=1 ∧ r=0 then 1 else 0)+48*(if k=3 ∧ r=1 then 1 else 0)+
  32*(if k=3 ∧ r=3 then 1 else 0)

def hot2 (k r : Nat) :=
  1098*tag 0 k+516*tag 1 k+216*tag 2 k+
  240*(if k=1 ∧ r=0 then 1 else 0)+144*(if k=3 ∧ r=1 then 1 else 0)

set_option synthInstance.maxSize 8192 in
theorem bills : ∀ S T J A B C : Fin 2,
    let r := A.val+B.val+C.val
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let R := rearFee k A+rearFee k B+rearFee k C
    let M := middle S T J A k+middle S T J B k+middle S T J C k
    4*R+5*M+176*tile k r+hot1 k r=22*value k ∧
    R+10*lowR A B C k+216*tile k r+144*shelf 1 k r+72*shelf 2 k r+hot2 k r=
       27*value k := by decide +kernel

end Ternary.Kookaburra
