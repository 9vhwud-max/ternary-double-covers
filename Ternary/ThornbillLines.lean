import Ternary.ThornbillCross

/-! The common direction of the three lines is exterior. -/
namespace Ternary.Thornbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}
theorem line_eq (L : List (Box 6)) (i : I) : nPair L i 1=Xi L i := by
  unfold nPair Xi
  apply congrArg (total L); funext x
  change Chough.bar i 1 x = if pairs x=1 then bit x i else 0
  rcases flag_alt x i with h|h <;> simp [Chough.bar,h]

def Parallel (L : List (Box 6)) (i : I) :=
  nPair L i 1=3 ∧ ∀ j, j≠i → nPair L j 1=0

theorem direction (h : Double L) (m : L.length=78) (p : 2≤many L s) :
    ∃ i, s≠i ∧ Parallel L i := by
  obtain ⟨a,b,_⟩ := ranks78 h m p
  obtain ⟨i,l,r⟩ := Joint.star h a b
  refine ⟨i,?_,(line_eq L i).trans l,fun j n => (line_eq L j).trans (r j n)⟩
  intro z
  subst i
  have := (minimum20 h m p).1
  rw [line_eq] at this
  omega

end Ternary.Thornbill
