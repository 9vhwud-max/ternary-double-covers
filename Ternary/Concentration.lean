import Ternary.Feedback
import Ternary.BridgeLetters
import Ternary.IslandBudget
import Ternary.MomentBound
import Ternary.CornerLight
import Ternary.WheelLines

/-! The counterexample would need simultaneous local and global
obstructions. No identification of the island with the deep witness
is assumed here. -/
namespace Ternary.Active
open Lower Chart Refine
variable {d : Nat} {L : List (Box d)}

structure Concentration (L : List (Box d)) : Prop extends Feedback L where
  island : ∃ K a i, Island L K a i ∧ subtotal K (count L) < census 1 1 K
  momentBudget : ∀ s, localSize L s →
      2 * coefficient s * 2^d ≤ (coefficient s + pivot s * (pivot s+1))*L.length
  six : (∀ i, sumI (component L i) ≤ 6) → 14*2^d ≤ 17*L.length
  defect : Five L → lossBudget L 3 5 10 < 2 * holes L
  number : Five L → 6*(2^d * (2^d-L.length)) ≤ deepCount L
  witness : Five L → ∃ c i, deep L i c ∧
    ∃ j k, j ≠ k ∧ reciprocal L c i j ∧ reciprocal L c i k
  patch : Five L → ∃ K a i, Island L K a i ∧ sumI (component L i) = 5 ∧
    census 1 1 K ≤ 1024 ∧ subtotal K (count L) < census 1 1 K ∧
    6 + 2*subtotal K (single L) ≤ bridgeIn L K

theorem deep_required (h : Double L) (w : Five L) :
    6*(2^d * (2^d-L.length)) ≤ deepCount L := by
  have := deep_bound h w
  rw [Nat.mul_sub,← Nat.mul_pow]
  change 6*(4^d-2^d*L.length) ≤ deepCount L
  omega

theorem concentration (h : Double L) (small : L.length < 2^d) : Concentration L := by
  refine ⟨feedback h small,isolate h small,fun _ => tuned h,six_components h,
    fun w => five_defect h w small,deep_required h,?_,fun w => focus_five h w small⟩
  intro w
  obtain ⟨c,i,e⟩ := exists_deep h w small
  exact ⟨c,i,e,two_reciprocal h e⟩

end Ternary.Active
