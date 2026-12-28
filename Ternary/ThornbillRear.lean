import Ternary.ThornbillDegrees

/-! A missing rank-five gap strengthens the integral degree prices. -/
namespace Ternary.Thornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
def Rear (L : List (Box 6)) (i : I) :=
  nGap L i 5=0 ∧ Goldfinch.S L i=48

theorem rear_three (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (d : Band L s t j α) (e : Six s t j a b c) :
    Rear L a ∧ Rear L b ∧ Rear L c := by
  have x := Chickadee.no_gap (L:=L) (i:=a) (fun _ v k => (mated d e v k).1)
  have y := Chickadee.no_gap (L:=L) (i:=b) (fun _ v k => (mated d e v k).2.1)
  have z := Chickadee.no_gap (L:=L) (i:=c) (fun _ v k => (mated d e v k).2.2)
  obtain ⟨_,_,sa,sb,sc,_⟩ := e
  have q := (axis_counts h m p).2
  exact ⟨⟨x,q a sa⟩,⟨y,q b sb⟩,⟨z,q c sc⟩⟩

theorem rear33 (h : Double L) (m : L.length=78) (p : 2≤many L s) (q : Rear L i) :
    33≤4*nPair L i 1+4*nPair L i 2+3*nPair L i 3 := by
  obtain ⟨_,_,_,_,_,f,g⟩ := ranks78 h m p
  obtain ⟨x,y⟩ := q
  have e := axis_split L i
  unfold Mesite.degree at e
  have := halves L i 5
  have := (basic_degrees h m p i).2.2
  omega

theorem integral (h : Double L) (m : L.length=78) (p : 2≤many L s)
    (q : Rear L i) {r : Nat} (a₀ : nPair L i 1=3*r) :
    14≤2*nPair L i 2+nPair L i 3+4*r ∧
    24≤3*nPair L i 2+2*nPair L i 3+8*r := by
  have := rear33 h m p q
  have := (basic_degrees h m p i).2.1
  omega

end Ternary.Thornbill
