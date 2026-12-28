import Ternary.BluejayCap

/-! Every common J pair forces additional incidences outside the two heavy triples. -/
namespace Ternary.Bluejay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem J_block (D : Hinge) (m : D.L.length=78) :
    Xij D.L D.t D.b=0 ∧ Xij D.L D.j D.b=0 := by
  obtain ⟨_,_,_,_,_,_,_,tb,_,_,jb,_⟩ := D.order
  have x := (J_four D m).1
  have y := Xij_symm D.L D.j D.t
  have u := single_edge D m D.t jb
  have v := single_edge D m D.j tb
  omega

theorem must_pay (D : Hinge) (m : D.L.length=78) :
    8≤Thornbill.edge D.L D.t D.b 3+Thornbill.edge D.L D.j D.b 3+nPair D.L D.c 3 := by
  have p := prof D m
  obtain ⟨_,_,_,_,_,_,_,tb,_,_,jb,_,_,_,bc,_⟩ := D.order
  have := p.cross tb
  have := p.cross jb
  have := (p.basic D.c).2
  have := J_block D m
  have := costs D m D.t; have := costs D m D.j
  have := costs D m D.b; have := costs D m D.c
  obtain ⟨_,_,qt,qj,h⟩ := central_rear D m
  rcases h with l|l
  · have := (p.central l).2 _ bc.symm
    have := p.central l
    omega
  have := (p.central l).2 _ bc
  have := p.central l
  omega

theorem extra_pay (D : Hinge) (m : D.L.length=78) :
    1≤Thornbill.edge D.L D.s D.c 3+Thornbill.edge D.L D.a D.c 3 := by
  obtain ⟨_,_,sa,_,sc,_,_,_,_,_,_,_,_,ac,_⟩ := D.order
  have p := prof D m
  have := p.cross sc; have := p.cross ac
  have := costs D m D.s; have := costs D m D.a; have := costs D m D.c
  have := halves D.L D.c 1; have := p.lines
  have := single_edge D m D.c sa
  have q := Xij_symm D.L D.s D.c
  have r := Xij_symm D.L D.a D.c
  have := central_rear D m
  omega

end Ternary.Bluejay
