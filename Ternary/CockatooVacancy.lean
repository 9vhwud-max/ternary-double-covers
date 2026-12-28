import Ternary.CockatooGap

/-! The unique residual position per colour of a marked plane. -/
namespace Ternary.Cockatoo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem one_vacancy (h : Double L) (d : Slot L true s t j u)
    (e : Six s t j a b c) (n : total L (tone a b l r (panel s t j u))=1) :
    ∃ v w, ∀ i k, cell L s t j u i k (tone a b l r (wing s t j u))=
      if i=v ∧ k=w then 0 else 1 := by
  obtain ⟨v,w,g⟩ := vacancy h d e l r
  have y := eight_cells h d e l r
  rw [n] at y
  have p := single_cell h d e l r
  refine ⟨v,w,?_⟩
  intro i k
  split
  · next q => rw [q.1,q.2,g]
  next q =>
    have := p i k
    have k₀ : cell L s t j u i k (tone a b l r (wing s t j u))≠0 :=
      fun z => q (two_gaps p y z g)
    omega

end Ternary.Cockatoo
