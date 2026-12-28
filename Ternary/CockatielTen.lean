import Ternary.CockatielEmpty

/-! Excluding the ten-edge branch, without a prescribed distribution of the five lines. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem left_bridge (h : Double L) (A : C L 0=0) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (x : Xi L s=0) (y : Xi L j=0)
    (p : Xij L s j≤2) : 9≤Xi L a+Xi L b+Xi L c+2*span L s a b c := by
  obtain ⟨_,_,_,_,sj,_⟩ := f.sep
  obtain ⟨_,_,_,ts,_,_,_,_,_,_,_,_,is',_⟩ := g.sep
  exact (rear_nine h A (reorder f.sep) x
    (off_centre h A g ts is' x) (small_even h A sj x (by omega))).1

theorem right_bridge (h : Double L) (A : C L 0=0) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) (x : Xi L t=0) (y : Xi L j=0)
    (p : Xij L t j≤2) : 9≤Xi L a+Xi L b+Xi L c+2*span L t a b c := by
  obtain ⟨_,_,_,st,_,_,_,_,_,_,_,_,ct,_⟩ := f.sep
  obtain ⟨_,_,_,_,tj,_⟩ := g.sep
  exact (rear_nine h A (cycle (reorder f.sep)) x
    (small_even h A tj x (by omega)) (off_centre h A f st ct x)).1

theorem floor_four (h : Double L) (m : L.length=78) (A : C L 0=0) (B : C L 1=5)
    (k : C L 2≤10) (f : Frame L s u a b c t j) (g : Frame L t v d e i s j)
    (l : head L s t j=0) :
    4≤span L s a b c+span L t a b c+span L j a b c := by
  have z := reorder f.sep
  have e := (readout L z).2.2
  have r := (corridor h m f g).1
  have y : Xi L j=0 := by unfold head at l; omega
  have t₀ := median h A f g y
  by_cases q : 4≤span L s a b c+span L t a b c+span L j a b c
  · exact q
  have p := t₀.2 (by omega) (by omega)
  have x : 3≤Xij L s j := by
    have h₀ : Xi L s=0 := by unfold head at l; omega
    have := left_bridge h A f g h₀ y
    omega
  have w : 3≤Xij L t j := by
    have h₀ : Xi L t=0 := by unfold head at l; omega
    have := right_bridge h A f g h₀ y
    omega
  exact (no_space h A B z k l (by omega) (by omega) p x w).elim

theorem eight_only (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    C L 0=0 ∧ C L 1=5 ∧ C L 2=8 := by
  obtain ⟨A,B,k⟩ := five_lines h m z
  refine ⟨A,B,?_⟩
  rcases k with w|w
  · exact w
  obtain ⟨s,t,j,a,b,c,d,e,i,u,v,f,g⟩ := crossing h m z
  obtain ⟨p,q⟩ := (tickets h m z f g).2.2 w
  have := floor_four h m A B (by omega) f g p
  omega

end Ternary.Cockatiel
