import Ternary.MegapodeAlign

/-! Joint prices at three marked directions of A type. -/
namespace Ternary.Solitaire
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- On a marked plane charge the J-only and A-only supports. -/
def label (A B C T J : Nat) :=
  if A+B+C=0 ∧ T=1 ∧ J=1 then 96 else
  if A=1 ∧ B=1 ∧ C+T+J=0 then 32 else 0

def corePrice (k S A B C : Nat) :=
  96*k+24*pointLine k+8*(Palmchat.fee k S+Palmchat.fee k A+Palmchat.fee k B)+
    (1+C)*Avocet.fee (k-C)

def charge (S A B C T J U V W : Nat) :=
  corePrice (S+A+B+C+T+J) S A B C+
    U*label A B C T J+V*label S B C T J+W*label S A C T J

def credit (S A B C T J U V W : Nat) :=
  384+3*2^(S+A+B+C+T+J)+48*(
    U*(V*Kestrel.mark (A+B+C) 0)+U*(W*Kestrel.mark (A+B+C) 0)+
    V*(W*Kestrel.mark (S+B+C) 0))

set_option synthInstance.maxSize 8192 in
/-- The parent inequality does not need a support filter. -/
theorem compare512 :
    ∀ S A B C T J U V W : Fin 2,
      charge S A B C T J U V W ≤ credit S A B C T J U V W := by
  decide +kernel

end Ternary.Solitaire
