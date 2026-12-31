import Ternary.IbisThreeLayers

/-! An upper bound on four ranks in one lower dimension. -/
namespace Ternary.IbisThree
open Cycle Lift
set_option maxHeartbeats 10830000
set_option maxRecDepth 10836

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
open IbisLift (part)
open IbisPrice (full)
theorem spreadPrice (P : Set (n+1)) :
    rank (part P 0)+rank (part P 1)+rank (part P 2)+rank (spread P)≤2*rank P := by
  have m := IbisUnion.sub (part P 0) (part P 1) (part P 2)
  obtain ⟨_,p,q⟩ := prices P
  unfold spread
  omega

theorem tracePrice (P : Set (n+1)) :
    rank (part P 0)+rank (part P 1)+rank (part P 2)+rank (trace P)≤2*rank P := by
  have a := spreadPrice P
  have b := lower P
  omega

theorem pairs (P : Set (n+1)) :
    rank (part P 0)+rank (part P 1)≤rank P ∧
    rank (part P 0)+rank (part P 2)≤rank P ∧
    rank (part P 1)+rank (part P 2)≤rank P := by
  obtain ⟨p,q,_⟩ := prices P
  exact ⟨Nat.le_trans (Nat.add_le_add_left (IbisOrder.left _ _) _) p,
    Nat.le_trans (Nat.add_le_add_left (IbisOrder.right _ _) _) p,
    Nat.le_trans (Nat.add_le_add_left (IbisOrder.right _ _) _) q⟩

end Ternary.IbisThree
