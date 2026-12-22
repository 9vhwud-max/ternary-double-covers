import Ternary.DawnDimCompact
import Ternary.DawnFindFour

/-! No rooted violation on four or fewer occurrences in any dimension. -/
namespace Ternary.DawnDim
open Lower Chart CometCore
variable {d : Nat} {C V : List (Box d)}

theorem widthFloor (h : Obstruction C V) : 3 ≤ width (C++V) id := by
  have q : ∃ a, a ∈ C++V := by
    obtain ⟨v,e⟩ := List.length_eq_one_iff.mp h.2.1
    exact ⟨v,by simp [e]⟩
  obtain ⟨j,c,e,y⟩ := compress id q
  have r := rootedMap h.1 c y
  have p := h.2.2.2.2.2.1
  rw [←e]
  exact DawnFind.first r (by rw [List.length_map];omega) (fun f => h.2.2.2.2.1 ((transfer c y).mp f))

theorem atLeastFour (h : Obstruction C V) : 4 ≤ C.length := by
  have := effective h
  have := widthFloor h
  omega

theorem atLeastFive (h : Obstruction C V) : 5 ≤ C.length := by
  have := atLeastFour h
  have z : C.length ≠ 4 := DawnFind.noFour h
  omega

theorem unboundedFour (r : Rooted C V) (p : 0 < C.length) (n : C.length ≤ 4) : Safe C := by
  apply Classical.byContradiction;intro no
  obtain ⟨A,U,h,t⟩ := descent r p no
  have := atLeastFive h
  omega

end Ternary.DawnDim
