import Ternary.KingletTable

/-! Restrict the finite inequality to an arbitrary actual parent. -/
namespace Ternary.Kinglet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem per_box (d : Band L s t j α) (e : Six s t j a b c) {x : Box 6} (p : x∈L) :
    chargeK (bit x s) (ht x s α) (bit x t) (bit x j) (bit x a) (bit x b)
      (bit x c) (outsideRank s x) (pairs x) ≤ capK (pairs x) := by
  have y : okay (bit x s) (ht x s α) (bit x t) (bit x j) (bit x a) (bit x b)
      (bit x c) := by
    intro w
    obtain ⟨u,n,r⟩ := Puffbird.selected (s:=s) (α:=α) x w
    rw [← back_eq e x]
    exact J_shape (d u n) p r
  have k : outsideRank s x = bit x t+bit x j+bit x a+bit x b+bit x c := by
    have := e.mass x; unfold outsideRank; omega
  have h (i : I) : bit x i<2 := by have := Kestrel.bits x i; omega
  have o : ht x s α<2 := by have := hit_cases x s α; omega
  rw [k,e.mass x]
  exact check_K ⟨_,h s⟩ ⟨_,o⟩ ⟨_,h t⟩ ⟨_,h j⟩ ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩ y

def stripe (L : List (Box 6)) (t j a : I) := cutPL L t a+cutPL L j a
def jSum (L : List (Box 6)) (t j : I) := Goldfinch.S L t+Goldfinch.S L j
def rSum (L : List (Box 6)) (a b c : I) := Goldfinch.S L a+Goldfinch.S L b+Goldfinch.S L c
def jCut (L : List (Box 6)) (t : I) :=
  total L (fun x => Palmchat.fee (pairs x) (bit x t))

end Ternary.Kinglet
