import Ternary.IbisLimitScale

/-! When no exceptional term has to be paid. -/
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
theorem ordinary (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (t : Prices (trace P)) (v : trace P≠full n) :
    2*O P≤2^(n+1)*rank P := by
  have z := IbisLimit.scale P
  have x := t.2 v
  rw [IbisWide.odd]
  have a := p.1
  have b := q.1
  have c := r.1
  omega

theorem normal (p : Prices (part P 0)) (q : Prices (part P 1)) (r : Prices (part P 2))
    (t : Prices (trace P)) (u : part P 0≠full n)
    (v : part P 1≠full n) (w : part P 2≠full n) :
    2*E P≤2^(n+1)*rank P := by
  have z := IbisLimit.scale P
  have x := t.1
  rw [IbisWide.even]
  have a := p.2 u
  have b := q.2 v
  have c := r.2 w
  omega

end Ternary.IbisJoint
