import Ternary.HoneyeaterGrid

/-! Two exact decompositions of 54 times the price. -/
namespace Ternary.Honeyeater
open Lower Chart
set_option maxHeartbeats 2420000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def rFee (k i : Nat) :=
  15*tag 0 k+14*tag 1 k+6*tag 2 k+
  16*Caracara.has 1 i k+22*Caracara.has 2 i k+12*Caracara.has 3 i k
def nFee (k i : Nat) :=
  6*tag 0 k+4*tag 1 k+3*tag 2 k+
  8*Caracara.has 1 i k+5*Caracara.has 2 i k+6*Caracara.has 3 i k

def frontFee (k S T J : Nat) :=
  156*(Caracara.has 1 T k+Caracara.has 1 J k)+72*Caracara.has 1 S k+
  108*(Caracara.has 2 T k+Caracara.has 2 J k)+36*(mark2 2 S T k+mark2 2 S J k)+
  72*mark2 2 T J k+144*mark2 3 T J k+72*(mark2 3 S T k+mark2 3 S J k)

def otherFee (k T J : Nat) :=
  120*(Caracara.has 1 T k+Caracara.has 1 J k)+
  36*(Caracara.has 2 T k+Caracara.has 2 J k)+72*mark2 2 T J k+144*mark2 3 T J k

set_option synthInstance.maxSize 8192 in
theorem prices64 : ∀ S T J A B C : Fin 2,
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    let R := rFee k A+rFee k B+rFee k C
    let N := nFee k A+nFee k B+nFee k C
    let M := (twicePL k T A+twicePL k T B+twicePL k T C)+
              (twicePL k J A+twicePL k J B+twicePL k J C)
    5*R+11*rFee k S+14*N+2*nFee k S+9*M+frontFee k S T J+
      1830*tag 0 k+924*tag 1 k+288*tag 2 k=54*Kookaburra.value k ∧
    2*R+2*rFee k S+20*N+20*nFee k S+9*M+9*(twicePL k S T+twicePL k S J)+otherFee k T J+
      1830*tag 0 k+996*tag 1 k+360*tag 2 k=54*Kookaburra.value k := by decide +kernel

def frontBill (L : List (Box 6)) (s t j : I) :=
  156*(Xi L t+Xi L j)+72*Xi L s+
  108*(nPair L t 2+nPair L j 2)+36*(Xij L s t+Xij L s j)+
  72*Xij L t j+144*Thornbill.edge L t j 3+72*(Thornbill.edge L s t 3+Thornbill.edge L s j 3)

def otherBill (L : List (Box 6)) (t j : I) :=
  120*(Xi L t+Xi L j)+36*(nPair L t 2+nPair L j 2)+72*Xij L t j+144*Thornbill.edge L t j 3

end Ternary.Honeyeater
