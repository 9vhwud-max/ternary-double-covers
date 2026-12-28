import Ternary.JuniperRear

/-! No transverse minimum can be at the centre. -/
namespace Ternary.Juniper
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- A central crossing forces a fourth edge which neither rank two
nor rank three can supply. -/
theorem no_centre (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j) :
    ¬Ready L c := by
  rintro ⟨v,y⟩
  have g := hub_aligned h f y
  let D : Hinge := ⟨L,s,t,j,c,a,b,u,v,h,Palmchat.switch f.sep,
    ⟨a,b,c,f⟩,⟨a,b,s,g⟩⟩
  have z : nPair L c 1=0 := (central_rear D m).2.1
  have e := lift_centre f
  have n : 0<Xij L s c := by omega
  have q : Xij L a b=3 ∧ Thornbill.edge L a b 3=0 := rear_forbidden D m n
  have k : tri L s a b≤Thornbill.edge L a b 3 := by
    unfold Kingbird.tri Thornbill.edge
    apply total_le; intro x _
    unfold Kingbird.pin bothAt; grind
  have := lift_pair f
  omega

end Ternary.Juniper
