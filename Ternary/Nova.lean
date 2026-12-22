import Ternary.NovaRate
import Ternary.NovaChangeTwo
import Ternary.NovaDistance
import Ternary.NovaPointStar
import Ternary.NovaGlobal

/-! Closing both finite tests of Appendix BF by simultaneous descent. -/
namespace Ternary.Nova
open Lower Chart DawnMix HaloAxis

/- Exact maxima of the sorted arithmetic relaxation, not realizability of a row. -/
def rowPrice (n x y z : Nat) : Nat :=
  let f := 2*n-(x+y+z)
  if n < x+y+z ∧ 3 ≤ f then
    MintDual.basic f + (MintDual.basic x+MintDual.basic y+MintDual.basic z) +
      16*min ((n-f)/3) (x/2)
  else 0

set_option maxHeartbeats 4200000 in
theorem maxima :
    (∀ z : Fin 13, ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
      rowPrice 13 x.val y.val z.val ≤ 433) ∧ rowPrice 13 6 6 11 = 433 ∧
    (∀ z : Fin 14, ∀ y : Fin (z.val+1), ∀ x : Fin (y.val+1),
      rowPrice 14 x.val y.val z.val ≤ 478) ∧ rowPrice 14 6 6 13 = 478 := by
  decide +kernel

theorem throughFourteen : Mint.FloorThrough 14 := by
  intro D
  induction D with
  | zero =>
    intro A M h s
    apply Nat.le_of_not_gt
    intro bad
    have := Mint.thirteen h bad
    omega
  | succ d ih =>
    intro A M h s
    apply Nat.le_of_not_gt
    intro bad
    refine NovaChangeTwo.impossibleOf (@strict) h s bad (KiteCore.faces ?_)
    intro i v
    have y : (restrictList A i v).length ≤ A.length := by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le
    exact ih _ _ (sliceMixed h i v) (by omega)

theorem no2034 : Mint.Test 11 13 2034 :=
  (Mint.testFourteen.mp throughFourteen).1

theorem no4081 : Mint.Test 12 14 4081 :=
  (Mint.testFourteen.mp throughFourteen).2

theorem fifteen {D : Nat} {A M : List (Box D)} (h : Mixed A M)
    (bad : A.length+M.length < 2^D) : 15 ≤ A.length := by
  apply Nat.le_of_not_gt
  intro s
  exact Nat.not_lt_of_ge (throughFourteen D A M h (by omega)) bad

end Ternary.Nova
