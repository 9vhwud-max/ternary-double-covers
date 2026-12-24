import Ternary.QuailTree
import Ternary.QuailSplit
import Ternary.QuailTwist
import Ternary.Five
import Ternary.LinnetWitness
import Ternary.LinnetPrice

/-! The exact five-dimensional ceiling at length 42, attained by a tree of three lines. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

def depth (L : List (Box 5)) := total L (fun b => 5+pairs b)

theorem ceiling {L : List (Box 5)} (h : Double L) : depth L ≤ 8*L.length+6 := by
  have p := Linnet.price h
  unfold Linnet.low at p
  have := Xylem.vol5 h
  have := Xylem.size5 L
  unfold depth
  rw [Xylem.sum5 L (fun j => 5+j)]
  omega

theorem optimum : (∀ L : List (Box 5), Double L → L.length = 42 → depth L ≤ 342) ∧
    Double tree ∧ tree.length=42 ∧ depth tree=342 := by
  refine ⟨fun L h m => ?_,tree_double,tree_ranks.1,?_⟩
  · have := ceiling h; omega
  · decide +kernel

theorem boost_ranks : patternBoost.length=41 ∧ C patternBoost 0=0 ∧ C patternBoost 1=3 ∧
    C patternBoost 2=16 ∧ C patternBoost 3=4 ∧ C patternBoost 4=12 ∧ C patternBoost 5=6 := by
  decide +kernel

end Ternary.Quail
