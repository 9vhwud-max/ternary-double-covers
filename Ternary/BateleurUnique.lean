import Ternary.BateleurBlank

/-! A second minimum would force two edges on a rear with only multiplicities zero or four. -/
namespace Ternary.Bateleur
open Lower Chart
set_option maxHeartbeats 2410000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra Cockatiel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem rear_two (h : Double L) (m : L.length=78) (z : sumI (many L)=2)
    (f : Frame L s u a b c t j) (g : Frame L t v d e i s j)
    (F : Petrel.Fork L j k₀) :
    Xij L a b+Xij L a c+Xij L b c=2 := by
  have p := reorder f.sep
  have A := F.a; have B := F.b; have y := F.two
  have q := tickets h m z f g
  have k : head L s t j=2 := by have w := q.1; unfold head at w ⊢; omega
  have s₀ : Xi L s=0 := by unfold head at k; omega
  have t₀ : Xi L t=0 := by unfold head at k; omega
  have := q.2.1 k
  have := (readout L p).2.2
  have := (corridor h m f g).1
  have := degree_four F s₀
  have := degree_four F t₀
  have := front_rows L p
  have := (edge_list L p).1
  omega

theorem exclude_pair (h : Double L) (m : L.length=78) : sumI (many L)≠2 := by
  intro z
  obtain ⟨A,B,K⟩ := eight_only h m z
  obtain ⟨r,k,F⟩ := Petrel.fork h A B (by omega)
  obtain ⟨s,t,j,a,b,c,d,e,i,u,v,f,g⟩ := crossing h m z
  have p := not_blank h m z f g F
  have l : Xi L j≤2 := by
    have w := (tickets h m z f g).1
    unfold head at w; omega
  have x : j=r := by
    by_cases a : j=r
    · exact a
    have n : j≠k := by intro y; subst j; have := F.three; omega
    exact (p (F.blank j a n)).elim
  subst r
  have q := rear_two h m z f g F
  obtain ⟨_,_,_,_,_,_,_,_,_,ja,jb,jc,_⟩ := reorder f.sep
  have := edge_away F ja.symm jb.symm; have := edge_away F ja.symm jc.symm
  have := edge_away F jb.symm jc.symm
  omega

theorem unique (h : Double L) (m : L.length=78) :
    sumI (many L)=1 ∧ Skylark.W L=755 := by
  have := remaining_marks h m
  have := exclude_pair h m
  omega

end Ternary.Bateleur
