import Ternary.JuniperLift

/-! The rear edge is invisible to all triples at a central crossing. -/
namespace Ternary.Juniper
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem leftovers (D : Hinge) (m : D.L.length=78) (n : 0<Xij D.L D.s D.a) :
    0<Xij D.L D.b D.c := by
  obtain ⟨st,sj,sa,sb,sc,tj,ta,tb,tc,ja,jb,jc,ab,ac,bc,r⟩ := D.order
  have x := (J_four D m).1
  have y : 0<Xij D.L D.t D.j := by omega
  have sa' : 0<Xij D.L D.a D.s := by rw [Xij_symm]; exact n
  have jt' : 0<Xij D.L D.j D.t := by rw [Xij_symm]; exact y
  have off {i k : I} (p : 0<Xij D.L i k) (u : D.b≠k) : Xij D.L D.b i=0 := by
    rw [Xij_symm]
    exact (single_edge D m i u).resolve_right (Nat.ne_of_gt p)
  have q := off n ab.symm; have l := off sa' sb.symm
  have w := off y jb.symm; have e := off jt' tb.symm
  obtain ⟨k,bk,kd,_⟩ := matching D m D.b
  rcases r k with h|h|h|h|h|h <;> subst k <;> first | contradiction | omega

theorem rear_forbidden (D : Hinge) (m : D.L.length=78)
    (n : 0<Xij D.L D.s D.a) :
    Xij D.L D.b D.c=3 ∧ Thornbill.edge D.L D.b D.c 3=0 := by
  have p := prof D m
  have q := leftovers D m n
  have k : 0<Xij D.L D.c D.b := by rw [Xij_symm]; exact q
  have eb := full_edge D m q
  have ec := full_edge D m k
  have yc := costs D m D.c
  have bc : D.b≠D.c := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_⟩ := D.order
    exact w
  obtain ⟨_,_,_,_,h⟩ := central_rear D m
  have t := Kingbird.eight D m
  have flip : Thornbill.edge D.L D.c D.b 3=Thornbill.edge D.L D.b D.c 3 := by
    unfold Thornbill.edge
    apply Sora.same; intro x _
    unfold bothAt; grind
  rcases h with l|l
  · have u := p.central l
    have z := u.2 _ bc.symm
    have a := Xij_symm D.L D.b D.c
    have := spoke_tax p bc.symm z l (by omega) (by omega)
    omega
  have u := p.central l
  have z := u.2 _ bc
  have a := Xij_symm D.L D.b D.c
  have := spoke_tax p bc z l (by omega) (by omega)
  omega

end Ternary.Juniper
