import Ternary.ScoterNeed

/-! One sufficient problem in dimension five with a fixed number of boxes. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem find_hot (h : Double L) (m : L.length=78) :
    ∃ i : I, ∃ v : Letter, (restrictList L i v).length=42 ∧
      130≤total (restrictList L i v) pairs := by
  apply Classical.byContradiction; intro n
  have z (i : I) (v : Letter) : hot (restrictList L i v)=0 := by
    unfold hot; split
    · rename_i p; exact False.elim (n ⟨i,v,p⟩)
    rfl
  have y := (concentration h m).2.1
  simp [across,sum3,z,sumI_zero] at y

/-- A purely five-dimensional sufficient condition, not assumed elsewhere. -/
theorem reduction (bound : ∀ B : List (Box 5), Double B → B.length=42 →
    total B pairs≤129) (h : Double L) : 79≤L.length := by
  have y := Umber.lower6 h
  by_cases m : L.length=78
  · obtain ⟨i,v,k,p⟩ := find_hot h m
    have := bound _ (restrict_double h i v) k
    omega
  omega

end Ternary.Scoter
