import Ternary.CockatielNine

/-! The blank rear direction cannot have degree two. -/
namespace Ternary.Cockatiel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird Scoter Lapland Goose Wattlebird Bushlark Bellminer Caracara Kookaburra
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem edge_list (L : List (Box 6)) (z : Six s t j a b c) :
    C L 2=Xij L s t+Xij L s j+Xij L t j+span L s a b c+span L t a b c+
      span L j a b c+Xij L a b+Xij L a c+Xij L b c ∧
    nPair L a 2=Xij L s a+Xij L t a+Xij L j a+Xij L a b+Xij L a c ∧
    nPair L b 2=Xij L s b+Xij L t b+Xij L j b+Xij L a b+Xij L b c ∧
    nPair L c 2=Xij L s c+Xij L t c+Xij L j c+Xij L a c+Xij L b c := by
  have u (r : I) : nPair L r 2=Xij L r s+Xij L r t+Xij L r j+
      Xij L r a+Xij L r b+Xij L r c := by
    rw [two_deg,Zinc.deg,z.sum]
  have diag (r : I) : Xij L r r=0 := by simp [Xij]
  have p0 := u s
  rw [diag] at p0
  have p1 := u t
  rw [diag,Xij_symm L t s] at p1
  have p2 := u j
  rw [diag,Xij_symm L j s,Xij_symm L j t] at p2
  have p3 := u a
  rw [diag,Xij_symm L a s,Xij_symm L a t,Xij_symm L a j] at p3
  have p4 := u b
  rw [diag,Xij_symm L b s,Xij_symm L b t,Xij_symm L b j,Xij_symm L b a] at p4
  have p5 := u c
  rw [diag,Xij_symm L c s,Xij_symm L c t,Xij_symm L c j,Xij_symm L c a,Xij_symm L c b] at p5
  have := Kingbird.pair_sum L z
  unfold span; omega

theorem no_space (h : Double L) (A : C L 0=0) (B : C L 1=5) (z : Six s t j a b c)
    (k : C L 2≤10) (l : head L s t j=0)
    (r : span L s a b c+span L t a b c=1) (q : span L j a b c=2)
    (w : (Xi L a=0 → Xij L j a=0) ∧ (Xi L b=0 → Xij L j b=0) ∧
         (Xi L c=0 → Xij L j c=0))
    (x : 3≤Xij L s j) (y : 3≤Xij L t j) : False := by
  have ⟨p,ea,eb,ec⟩ := edge_list L z
  have d := (readout L z).2.2
  obtain ⟨_,_,sa,sb,sc,_,ta,tb,tc,_⟩ := z
  unfold head at l d
  have n : Xij L a b+Xij L a c+Xij L b c≤1 := by omega
  unfold span at r
  have u (i : I) := Xi_no_one h A i
  have e (i : I) (si : s≠i) (ti : t≠i) (v : Xi L i=0) :
      2≤nPair L i 2 ∧ Xij L s i≠1 ∧ Xij L t i≠1 := by
    have b := (Caracara.vertex h i).1
    rw [one_deg] at b
    exact ⟨by omega,not_single h A si (by omega) v,not_single h A ti (by omega) v⟩
  have := u a; have := u b; have := u c
  by_cases va : Xi L a=0
  · have := e a sa ta va; have := w.1 va; omega
  by_cases vb : Xi L b=0
  · have := e b sb tb vb; have := w.2.1 vb; omega
  have vc : Xi L c=0 := by omega
  have := e c sc tc vc; have := w.2.2 vc; omega

end Ternary.Cockatiel
