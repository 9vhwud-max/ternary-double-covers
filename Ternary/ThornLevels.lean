import Ternary.ThornBase
import Ternary.RowanSharp

/-! The rank cut applies to any five-dimensional minimum. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def hist (L : List (Box 5)) : Counts :=
  ⟨C L 0,C L 1,C L 2,C L 3,C L 4,C L 5⟩

theorem eligible_hist {L : List (Box 5)} (h : Double L) (m : L.length = 41) :
    eligible (hist L) = true := by
  simp [eligible,hist,Counts.K]
  have r := Rowan.max_marks h m
  unfold marks at r
  have := Rowan.anchor h m
  have := (Yarrow.layers5 h).1
  have := (Yarrow.layers5 h).2.1
  have := Yarrow.lift_three h
  have := Rowan.minimum_price h m
  by_cases a : C L 0 = 0
  · have u := fourteen h m a
    have v := Rowan.at_five h m a
    have w := Rowan.at_seven h m a
    have y := Zinc.rank_gap h a
    grind
  · grind

theorem profile_hist {L : List (Box 5)} (h : Double L) (m : L.length=41)
    {k : Nat} (l : k ≤ marks L) : hist L ∈ profiles k :=
  profiles_in ((size5 L).trans m) (vol5 h) l (eligible_hist h m)

end Ternary.Thorn
