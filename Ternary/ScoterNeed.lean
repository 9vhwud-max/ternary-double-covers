import Ternary.ScoterCharge

/-! The budget over all axes and both possible sums of section sizes. -/
namespace Ternary.Scoter
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill Batara Megapode Solitaire Brolga Partridge Firecrest Prionbird Kingbird Juniper Bluejay Sunbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l α β : Letter}

variable {k o δ ε y : Letter}

variable {d e f g k₀ v₀ w₀ : I}

theorem three_charges (h : Double L) (i : I) :
    sum3 (fun v => total (restrictList L i v) pairs)+369 ≤
      6*depth L i+2*many L i+sum3 (fun v => excess (restrictList L i v)) ∧
    sum3 (fun v => excess (restrictList L i v)) ≤
      3*sum3 (fun v => hot (restrictList L i v)) := by
  have := charge (restrict_double h i 0)
  have := charge (restrict_double h i 1)
  have := charge (restrict_double h i 2)
  simp only [sum3,depth,many]
  omega

theorem all_charges (h : Double L) :
    energy L+2214 ≤ 6*Skylark.W L+2*sumI (many L)+across L excess ∧
    across L excess ≤ 3*across L hot := by
  have x := sumI_mono (fun i => (three_charges h i).1)
  have y := sumI_mono (fun i => (three_charges h i).2)
  rw [sumI_add,show sumI (fun _ : I => 369)=2214 from rfl,
    sumI_add,sumI_add,sumI_mul,sumI_mul,total_depth] at x
  rw [sumI_mul] at y
  exact ⟨x,y⟩

theorem needed (h : Double L) (m : L.length=78) :
    5*Skylark.W L ≤ 3762 + 2*sumI (many L)+across L excess := by
  have := hot_floor h m
  have := (all_charges h).1
  omega

/-- Simultaneous count and excess requirements at both possible widths. -/
theorem concentration (h : Double L) (m : L.length=78) :
    4≤across L excess ∧ 2≤across L hot ∧
    (Skylark.W L=755 → 9≤across L excess ∧ 3≤across L hot) ∧
    (sumI (many L)=1 → 11≤across L excess ∧ 4≤across L hot) := by
  have := needed h m
  have := (all_charges h).2
  have := remaining_marks h m
  omega

end Ternary.Scoter
