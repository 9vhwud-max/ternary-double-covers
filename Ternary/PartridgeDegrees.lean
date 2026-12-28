import Ternary.PartridgeMixed

/-! Front and rear pair floors under the size-78 assumption. -/
namespace Ternary.Partridge
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem single47 (D : Nest) (m : D.L.length=78) (i : I) :
    47≤Goldfinch.S D.L i := by
  have e := depth_floor D.cov m i
  rw [depth_eq,total_plus,total_const,m] at e
  unfold Goldfinch.S
  omega

theorem front141 (D : Nest) (m : D.L.length=78) :
    141≤total D.L D.q := by
  have p := Nat.add_le_add (Nat.add_le_add (single47 D m D.s)
    (single47 D m D.t)) (single47 D m D.j)
  unfold Goldfinch.S at p
  rw [← total_plus,← total_plus] at p
  exact p

theorem marked_one (d : Slot L true s t j u) : Ready L s := by
  obtain ⟨_,_,_,f⟩ := d
  exact ⟨u,f.minimum⟩

theorem only_front (D : Nest) (i : I) (p : Ready D.L i) :
    i=D.s ∨ i=D.t ∨ i=D.j := by
  obtain ⟨_,_,_,f⟩ := D.one
  have t := marked_one D.two
  have j := marked_one D.three
  obtain ⟨a,b,k,_,_,_⟩ := f.trio D.cov
  obtain ⟨st,sj,_,_,_,tj,_⟩ := D.order
  have := k D.t t; have := k D.j j; have := k i p
  grind -lia

theorem rear144 (D : Nest) (m : D.L.length=78) :
    144≤total D.L D.r := by
  obtain ⟨_,_,sa,sb,sc,_,ta,tb,tc,ja,jb,jc,_⟩ := D.order
  have y (i : I) (a : D.s≠i) (b : D.t≠i) (c : D.j≠i) : ¬Ready D.L i := by
    intro n; have := only_front D i n; grind -lia
  exact rear_pairs D.cov m D.order (y _ sa ta ja) (y _ sb tb jb) (y _ sc tc jc)

end Ternary.Partridge
