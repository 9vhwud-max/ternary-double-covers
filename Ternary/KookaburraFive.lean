import Ternary.KookaburraBudgets

/-! Both point and seven-line alternatives fail at any crossing. -/
namespace Ternary.Kookaburra
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem paired {d : Nat} {L : List (Box d)} (h : Double L) (a : C L 0=2)
    (b : C L 1=0) (c : C L 2=2*d) (i : Fin d) :
    ∃ j, i≠j ∧ Xij L i j=4 ∧ ∀ k, k≠j → Xij L i k=0 := by
  obtain ⟨x,R,hx,p,_,H,z,e,_,_,ranks⟩ := Harrier.with_parts h a b
  obtain ⟨j,j0,r⟩ := star H z e
  have jn : j=0 := by
    by_cases q : j=0
    · exact q
    have := r 0 (Ne.symm q); omega
  subst j
  have k : C (Hazel.rise x R) 2 = 2*d := by rw [ranks 1 (by decide),b,Nat.add_zero,c]
  obtain ⟨g,G⟩ := (matching_bound H z j0 r).2 (by rw [k,Nat.add_sub_cancel])
  exact Harrier.mates hx p G i

theorem point_free (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    C L 0=0 := by
  have y := three_caps h m z
  have := Hazel.pair_price (by decide) h
  have := vol6 h
  by_cases p : C L 0=0
  · exact p
  have a₀ : C L 0=2 := by omega
  have b₀ : C L 1=0 := by omega
  have c₀ : C L 2=2*6 := by omega
  obtain ⟨s,t,j,a,b,c,d,e,i,u,v,f,g⟩ := crossing h m z
  have nil (i : I) : nPair L i 1=0 := by have := halves L i 1; omega
  have x := rods h m f g
  have := lift_centre f
  have := lift_centre g
  have := nil c; have := nil i; have := nil j
  obtain ⟨r,_,k,w⟩ := paired h a₀ b₀ c₀ s
  by_cases q : c=r
  · subst c; omega
  have := w c q
  omega

theorem five_lines (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    C L 0=0 ∧ C L 1=5 ∧ (C L 2=8 ∨ C L 2=10) := by
  have x := three_caps h m z
  have a₀ := point_free h m z
  have := Hazel.base_price h
  have := Caracara.no_three h m a₀
  have := vol6 h
  have b₀ : C L 1=5 := by
    by_cases q : C L 1=7
    · have := Avocet.seven (by decide) h a₀ q; omega
    omega
  have := (sparse_axes h a₀).1 b₀
  omega

end Ternary.Kookaburra
