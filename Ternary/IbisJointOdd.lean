import Ternary.IbisJointOrdinary

/-! Closing the odd-star inequality at a full trace. -/
namespace Ternary.IbisJoint
open Cycle Lift
set_option maxHeartbeats 10950000
set_option maxRecDepth 10956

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
open IbisThree (trace spread)
open IbisSlice (comp)
open IbisWide (E O wt)
open IbisSettle (Win read oddStars)
open IbisWindow (windows)
open IbisNonzero (Live)
open IbisLimit (Prices)
theorem exceptional (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (t : Prices (trace P)) (v : trace P=full n) :
    2*O P≤2^(n+1)*rank P := by
  have z := IbisLimit.scale P
  have x := IbisLimit.total _ t
  have a := p.1
  have b := q.1
  have c := r.1
  rw [IbisWide.odd]
  rcases IbisRange.alternative v with h|h|h|h
  · have s := IbisLimit.saved _ h; omega
  · have s := IbisLimit.saved _ h; omega
  · have s := IbisLimit.saved _ h; omega
  have s := IbisLimit.bonus v h
  omega

theorem odd (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (t : Prices (trace P)) : 2*O P≤2^(n+1)*rank P := by
  by_cases v : trace P=full n
  · exact exceptional p q r t v
  exact ordinary p q r t v

end Ternary.IbisJoint
