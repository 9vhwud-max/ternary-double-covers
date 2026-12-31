import Ternary.IbisUnionRank

/-! Point updates before and after deleting the head. -/
namespace Ternary.IbisCarry
open Cycle Lift
set_option maxHeartbeats 10800000
set_option maxRecDepth 10806

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
def rest (z : Pt (n+1)) : Pt n := fun i => z i.succ

@[simp] theorem strip (a : Fin 3) (x : Pt n) : rest (grow a x)=x := by
  funext i; simp [rest]

theorem head (z : Pt (n+1)) (a : Fin 3) :
    rest (TraceLine.set z 0 a)=rest z := by
  funext i; exact TraceLine.there (Fin.succ_ne_zero i)

theorem shift (z : Pt (n+1)) (a : Fin 3) (i : Fin n) :
    rest (TraceLine.set z i.succ a)=TraceLine.set (rest z) i a := by
  funext j; simp [rest,TraceLine.set]

theorem first (z : Pt (n+1)) (a : Fin 3) (i : Fin n) :
    TraceLine.set z i.succ a 0=z 0 := TraceLine.there (Ne.symm (Fin.succ_ne_zero i))

end Ternary.IbisCarry
