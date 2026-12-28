import Ternary.BluejayCross

/-! A support tax from four mixed double cuts. -/
namespace Ternary.Sunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- Supports which spend one full unit of the four-cut price. -/
def prized (S T J A B C : Nat) :=
  if (J=1 ∧ 0<S+T ∧ A+B+C=0) ∨ (A+B+C=3 ∧ J=0) ∨
      (A=B ∧ B=1 ∧ S+T+J+C=0) then 1 else 0

def tax (L : List (Box 6)) (s t j a b c : I) :=
  total L (fun x => prized (bit x s) (bit x t) (bit x j) (bit x a) (bit x b) (bit x c))

def cuts4 (L : List (Box 6)) (s t a b : I) :=
  Kinglet.stripe L s t a+Kinglet.stripe L s t b

set_option synthInstance.maxSize 4096 in
theorem price64 : ∀ S T J A B C : Fin 2,
    let k := S.val+T.val+J.val+A.val+B.val+C.val
    48*(k+(if k=6 then 1 else 0))+21*pointLine k+24*J.val+
      2*rearFee k C+3*(stripFee k S T A+stripFee k S T B)+24*prized S T J A B C ≤
    168+3*2^k := by decide +kernel

theorem tax_price (e : Six s t j a b c) (L : List (Box 6)) :
    48*(total L pairs+C L 6)+21*total L (fun x => pointLine (pairs x))+
      24*Goldfinch.S L j+2*centreCost L c+3*cuts4 L s t a b+
      24*tax L s t j a b c ≤ 168*L.length+3*total L (fun x => 2^pairs x) := by
  rw [← total_const L 168]
  simp only [C,Goldfinch.S,centreCost,cuts4,Kinglet.stripe,cutPL,tax,← total_scale,← total_plus]
  apply total_le; intro x _
  have h (i : I) : bit x i<2 := Nat.lt_succ_of_le (Kestrel.bits x i)
  rw [e.mass x]
  exact price64 ⟨_,h s⟩ ⟨_,h t⟩ ⟨_,h j⟩ ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩

end Ternary.Sunbird
