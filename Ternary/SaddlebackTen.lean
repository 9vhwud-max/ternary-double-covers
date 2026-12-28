import Ternary.SaddlebackEquality

/-! Oddness of the six tight tickets leaves one rank vector. -/
namespace Ternary.Saddleback
open Lower Chart
set_option maxHeartbeats 2450000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel Bateleur Honeyeater Potoo Jacamar
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

variable {r z : I}

theorem even_ticket (F : Petrel.Fork L r z) (x : Xi L t=0) (d : nPair L t 2=4)
    (y : Xi L i=0) (a : Xij L t i=0) : ticket L t i≠11 := by
  have := blank F y
  unfold ticket S; omega

theorem reject_eight (h : Double L) (A : C L 0=0) (B : C L 1=5)
    (K : C L 2=8) (T : C L 3=21) (f : Frame L s u a b c t j) : False := by
  obtain ⟨r,z,F⟩ := Petrel.fork h A B (by omega)
  have p := reorder f.sep
  obtain ⟨k,x,_,e⟩ := equality F T f
  have w := (Jacamar.rows L p).1
  unfold Cockatiel.span at w
  have := blank F x
  have d : nPair L t 2=4 := by omega
  obtain ⟨ta,tb,tc⟩ := (sixty_six h A B p).2 e
  have y : Xi L a=0 ∨ Xi L b=0 ∨ Xi L c=0 := by
    have v := (Cockatiel.readout L p).2.2
    have := Xi_no_one h A a; have := Xi_no_one h A b; have := Xi_no_one h A c
    unfold Cockatiel.head at v; omega
  rcases y with y|y|y
  · exact even_ticket F x d y (by omega) ta
  · exact even_ticket F x d y (by omega) tb
  exact even_ticket F x d y (by omega) tc

theorem only_ten (h : Double L) (m : L.length=78) :
    C L 0=0 ∧ C L 1=5 ∧ C L 2=10 ∧ C L 3=16 ∧ C L 4=28 ∧ C L 5=12 ∧ C L 6=7 := by
  obtain ⟨A,B,G,lo|hi⟩ := Jacamar.two_lists h m
  · obtain ⟨s,u,a,b,c,t,j,f⟩ := Bateleur.have_frame h m
    exact (reject_eight h A B lo.1 lo.2.1 f).elim
  exact ⟨A,B,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,G⟩

end Ternary.Saddleback
