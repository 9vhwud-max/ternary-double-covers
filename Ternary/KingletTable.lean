import Ternary.GroundjayAligned

/-! A rank price on a parallel band. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def planeFee (k : Nat) :=
  if k=1 then 428 else if k=3 then 400 else if k=4 then 512 else 416

def rearFee (k b : Nat) := (1+b)*low5 (k-b)

def stripFee (k T J a : Nat) := twicePL k T a+twicePL k J a

def chargeK (S Y T J A B C r k : Nat) :=
  84*pointLine k+(1+S-Y)*planeFee r+416*Y+304*(T+J)+208*(A+B+C)+
  6*(Palmchat.fee k T+Palmchat.fee k J)+
  8*(rearFee k A+rearFee k B+rearFee k C)+
  7*(stripFee k T J A+stripFee k T J B+stripFee k T J C)+
  400*(if k=6 then 1 else 0)

def capK (k : Nat) := 1440+512*((if k=5 then 1 else 0)+2*(if k=6 then 1 else 0))

def okay (S Y T J A B C : Nat) :=
  0<1+S-Y →
    (A+B+C=0 → T=1 ∧ J=1) ∧
    (A+B+C=1 ∨ A+B+C=2 → T=0 ∧ J=0)

set_option synthInstance.maxSize 8192 in
theorem check_K :
    ∀ (S Y T J A B C : Fin 2), okay S Y T J A B C →
      chargeK S Y T J A B C (T.val+J.val+A.val+B.val+C.val)
        (S.val+T.val+J.val+A.val+B.val+C.val) ≤
        capK (S.val+T.val+J.val+A.val+B.val+C.val) := by
  unfold okay
  decide +kernel

end Ternary.Kinglet
