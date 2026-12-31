import Ternary.IbisRangeStrict

/-! Slices commute with addition and complementation. -/
namespace Ternary.IbisSlice
open Cycle Lift
set_option maxHeartbeats 10850000
set_option maxRecDepth 10856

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
def add (X Y : Set n) : Set n := fun x => X x ^^ Y x

def comp (X : Set n) : Set n := fun x => !X x

theorem partAdd {Q : Set (n+1)} (a : Fin 3) :
    part (add P Q) a=add (part P a) (part Q a) := rfl

theorem compAdd (X : Set n) : comp X=add X (full n) := by
  funext x; simp [comp,add,full]

theorem partComp (a : Fin 3) : part (comp P) a=comp (part P a) := rfl

theorem partFull (n : Nat) (a : Fin 3) : part (full (n+1)) a=full n := rfl

theorem partNil (n : Nat) (a : Fin 3) :
    part (IbisPrice.nil (n+1)) a=IbisPrice.nil n := rfl

end Ternary.IbisSlice
