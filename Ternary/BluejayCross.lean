import Ternary.BluejayDebt

/-! Eliminate both A positions. Each crossing must be of type J. -/
namespace Ternary.Bluejay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

/-- No support system can pay for four additional triples on the two
marked axes and the unused A partner. -/
theorem triple_cap3 (D : Hinge) (m : D.L.length=78) :
    tri D.L D.s D.a D.b≤3 := by
  have := J_four D m
  have := must_pay D m
  have := extra_pay D m
  have := triple_capacity D.order D.L
  have := (prof D m).triples
  omega

theorem no_A (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j) :
    ¬Ready L a := by
  rintro ⟨v,y⟩
  have g := align_side h f y
  let D : Hinge := ⟨L,s,t,j,a,b,c,u,v,h,
    Palmchat.switch (Motacilla.rear_cycle f.sep),⟨a,b,c,f⟩,⟨s,b,c,g⟩⟩
  have n : tri L s a b≤3 := triple_cap3 D m
  have k : tri L a s b=tri L s a b := by
    unfold Kingbird.tri
    apply Sora.same; intro x _
    unfold Kingbird.pin; grind
  have q := lift_pair f
  have r := lift_pair g
  have w : Xij L b s=0 ∨ Xij L b a=0 := single_edge D m b f.sep.1
  rw [Xij_symm L b s,Xij_symm L b a] at w
  omega

theorem only_J (h : Double L) (m : L.length=78) (f : Frame L s u a b c t j)
    (si : s≠i) (q : Ready L i) : i=t ∨ i=j := by
  have na := no_A h m f
  have nb := no_A h m f.ab
  have nc := Juniper.no_centre h m f
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r⟩ := f.sep
  rcases r i with x|x|x|x|x|x <;> grind -lia

end Ternary.Bluejay
