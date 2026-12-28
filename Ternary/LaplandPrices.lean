import Ternary.LaplandSpare

/-! Two prices on 512 binary and rear-rank rows. -/
namespace Ternary.Lapland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

def rearCut (s t j : I) (u : Letter) (n : Nat) : Weight :=
  fun x => ht x s u * rk s t j n x

theorem one_three (f : Frame L s u a b c t j) :
    total L (rearCut s t j u 1)=3 := by
  unfold rearCut
  simp only [rk,J_back f]
  exact f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 1)

theorem front_twelve (f : Frame L s u a b c t j) :
    total L (rearCut s t j u 0)=12 := by
  unfold rearCut
  simp only [rk,J_back f]
  exact f.cost (fun a b c _ _ => Kestrel.mark (a+b+c) 0)

set_option synthInstance.maxSize 8192 in
theorem prices : ∀ (S T J U V C I : Fin 2) (r : Fin 4),
    C.val≤r.val → I.val≤r.val →
    (U.val=1 → r.val=0 → T.val=1 ∧ J.val=1) →
    (V.val=1 → r.val=0 → S.val=1 ∧ J.val=1) →
    let k := S.val+T.val+J.val+r.val
    (if k=0 then 1 else 0)+(if k=1 then 1 else 0)+
        (if k=2 ∧ S.val=1 ∧ C.val=1 then 1 else 0)+
        (if k=2 ∧ T.val=1 ∧ I.val=1 then 1 else 0) ≤
      (if k=1 ∧ J.val=1 then 1 else 0)+U.val*Kestrel.mark r 1+
        V.val*Kestrel.mark r 1+(if J.val=0 ∧ U.val=0 ∧ V.val=0 then 1 else 0) ∧
    U.val*Kestrel.mark r 0+V.val*Kestrel.mark r 0 ≤
      (if k=2 ∧ S.val=1 ∧ J.val=1 then 1 else 0)+
      (if k=2 ∧ T.val=1 ∧ J.val=1 then 1 else 0)+
      (if k=3 ∧ S.val=1 ∧ T.val=1 ∧ J.val=1 then 1 else 0)+
      U.val*(V.val*Kestrel.mark r 0) := by decide +kernel

end Ternary.Lapland
