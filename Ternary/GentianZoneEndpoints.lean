import Ternary.FuchsiaCoverTernary

/-! A binary parametrization of the marks of one side. -/
namespace Ternary.GentianZone
open Cycle Lift
set_option maxHeartbeats 17870000
set_option maxRecDepth 17876

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
def endAt (s : Side) (v : Bool) : Cut :=
  match s with
  | .one a => if v then none else some a
  | .omitOne a => if v then some (a+1) else some (a+2)

def within (B : Box n) (f : Window n → Nat) :=
  census 1 1 (fun x => seen true x B * f x)

theorem atMark (s : Side) (v : Bool) : see true (endAt s v) s=1 := by
  cases s with
  | one a => revert a v; decide
  | omitOne a => revert a v; decide

end Ternary.GentianZone
