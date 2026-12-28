import Ternary.GroundjayTable

/-! Reassemble the row costs over the parent list. -/
namespace Ternary.Groundjay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem row_bound (f : Frame L s u a b c t j) (g : Frame L s v t j c a b)
    (p : u≠α) (q : v≠α) (r : u≠v) {x : Box 6} (px : x∈L) :
    boxCost (bit x a) (bit x b) (bit x c) (bit x t) (bit x j)
      (ht x s u) (ht x s v) (ht x s α) (outsideRank s x) (pairs x)≤306 := by
  have e := hits3 x s p q r
  have := Kestrel.bits x s
  have h (i : I) : bit x i<2 := by have := Kestrel.bits x i; omega
  have k (l : Letter) : ht x s l<2 := by have := hit_cases x s l; omega
  have y := row_rank f.sep x p q r
  have z : outsideRank s x=Palmchat.rank (bit x a) (bit x b) (bit x c)
      (bit x t) (bit x j) := by unfold outsideRank; omega
  rw [z,y]
  exact finite ⟨_,h a⟩ ⟨_,h b⟩ ⟨_,h c⟩ ⟨_,h t⟩ ⟨_,h j⟩
    ⟨_,k u⟩ ⟨_,k v⟩ ⟨_,k α⟩ ⟨by simp only; omega,by simp only; omega,accepts f px⟩
    (accepts g px)

def four (L : List (Box 6)) (a b t j : I) :=
  Goldfinch.S L a+Goldfinch.S L b+Goldfinch.S L t+Goldfinch.S L j

theorem total_bound (f : Frame L s u a b c t j) (g : Frame L s v t j c a b)
    (p : u≠α) (q : v≠α) (r : u≠v) :
    24*total L (fun x => pointLine (pairs x))+
    Violet.row L s u a b c t j swapPrice+Violet.row L s v t j c a b swapPrice+
    6*cutFee L s α (Bellbird.atRank s high5)+70*four L a b t j+26*Goldfinch.S L c+
    4*centreCost L c+3*grid L a b t j≤306*L.length := by
  rw [← total_const L 306]
  simp only [Violet.row,cutFee,four,Goldfinch.S,centreCost,grid,cutPL,← total_scale,← total_plus]
  apply total_le; intro x px
  exact row_bound f g p q r px

end Ternary.Groundjay
