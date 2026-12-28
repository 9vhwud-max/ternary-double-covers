import Ternary.PrionbirdMasks

/-! Two complementary prices checked on the same 125 signatures. -/
namespace Ternary.Prionbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- The two marked planes see the same J pair, so their last three
flags both have the indicated support patterns. -/
def allowed (T J U d : Nat) :=
  U=1 → (d=0 → T=1 ∧ J=1) ∧ (d=1 ∨ d=2 → T=0 ∧ J=0)

def marks (S A B C U V i : Nat) :=
  U*Kestrel.mark (A+B+C) i+V*Kestrel.mark (S+B+C) i

def otherPay (S A U V k : Nat) (F : Nat → Nat) :=
  (1+S-U)*F (k-S)+(1+A-V)*F (k-A)

def charge1 (S T J A B C U V k : Nat) :=
  1648*k+600*pointLine k+728*marks S A B C U V 1+
  312*marks S A B C U V 2+1336*marks S A B C U V 0+
  32*(rearFee k B+rearFee k C)+55*(stripFee k T J B+stripFee k T J C)+
  52*otherPay S A U V k low5

def credit1 (A B C U V k : Nat) :=
  6592+640*(U*(V*Kestrel.mark (A+B+C) 0))+
  1648*((if k=5 then 1 else 0)+2*(if k=6 then 1 else 0))

def hFee (k b : Nat) := (1+b)*Avocet.fee (k-b)
def omit5 (k b : Nat) := if k=5 ∧ b=0 then 1 else 0

def charge2 (S T J A B C U V k : Nat) :=
  116*2^k+320*k+200*pointLine k+598*marks S A B C U V 1+
  372*marks S A B C U V 2+
  120*(U*Kestrel.mark (k-S) 3+V*Kestrel.mark (k-A) 3)+
  996*marks S A B C U V 0+
  240*(T+J+(omit5 k T+omit5 k J))+
  5*(hFee k B+hFee k C)+33*(stripFee k T J B+stripFee k T J C)+
  12*otherPay S A U V k low5+5*otherPay S A U V k Avocet.fee+
  1056*(if k=6 then 1 else 0)

def credit2 (A B C U V k : Nat) :=
  4096+608*(U*(V*Kestrel.mark (A+B+C) 0))+
  1696*((if k=5 then 1 else 0)+4*(if k=6 then 1 else 0))

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 7800000 in
theorem numeric125 : ∀ (S T J A B C U V : Fin 2),
    allowed T J U (A.val+B.val+C.val) → allowed T J V (S.val+B.val+C.val) →
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    charge1 S T J A B C U V k≤credit1 A B C U V k ∧
    charge2 S T J A B C U V k≤credit2 A B C U V k := by
  unfold allowed
  decide +kernel

end Ternary.Prionbird
