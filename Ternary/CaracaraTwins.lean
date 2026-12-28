import Ternary.CaracaraRear

/-! All two-plane profiles must satisfy a joint rear budget. -/
namespace Ternary.Caracara
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem reorder (z : Six s a b c t j) : Six s t j a b c := by
  obtain ⟨sa,sb,sc,st,sj,ab,ac,at',aj,bc,bt,bj,ct,cj,tj,r⟩ := z
  refine ⟨st,sj,sa,sb,sc,tj,at'.symm,bt.symm,ct.symm,
    aj.symm,bj.symm,cj.symm,ab,ac,bc,?_⟩
  intro i
  rcases r i with l|l|l|l|l|l <;> simp [l]

theorem q_swap (L : List (Box 6)) (s t j : I) :
    tri L t s j=tri L s t j := by
  change Sora.count L t s j=Sora.count L s t j
  unfold Sora.count; rw [Sora.cube12]

theorem weight (h : Double L) (m : L.length=78) (z : Six s t j a b c) :
    49*C L 0+34*C L 1+20*C L 2+8*C L 3+16*C L 6+16*Skylark.W L=12690 ∧ 7≤C L 6 := by
  have p : Skylark.W L = 6*L.length+total L pairs := by
    unfold Skylark.W; rw [total_plus,total_const]
  rw [sum6 L (fun k => k)] at p
  have := seven_masks h m z
  have := vol6 h
  have := size6 L
  omega

/-- A pair of minimum planes forces enough low ranks on their common rear. -/
theorem two_rears (h : Double L) (f : Frame L s u a b c t j)
    (g : Frame L t v d e i s j) :
    564≤18*C L 0+20*C L 1+19*C L 2+20*C L 3 := by
  have p : 12≤Xij L t j+tri L s t j := lifted f
  have r : 12≤Xij L s j+tri L t s j := lifted g
  rw [q_swap] at r
  have := (demand h (reorder f.sep)).1
  have := capacity L (reorder f.sep)
  omega

theorem twin_bound (h : Double L) (m : L.length=78) (z : sumI (many L)=2) :
    209*C L 0+130*C L 1+62*C L 2≤1442 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,f,g⟩ := crossing h m z
  have := two_rears h f g
  have := weight h m f.sep
  have := remaining_marks h m
  omega

end Ternary.Caracara
