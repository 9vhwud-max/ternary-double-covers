import Ternary.TraceMarginalTogether

/-! Zero tests on an arbitrary binary region of the ternary cube. -/
namespace Ternary.IbisRegion
open Cycle Lift
set_option maxHeartbeats 10750000
set_option maxRecDepth 10756

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
abbrev Set (n : Nat) := Pt n → Bool

def Within (X : Set n) (A : List (Pt n)) := ∀ x∈A, X x=true

def Zero (X F : Set n) := ∀ x, X x=true → F x=false

def Reads (X : Set n) (A : List (Pt n)) :=
  ∀ F, Even F → Null A F → Zero X F

def Basis (X : Set n) (A : List (Pt n)) :=
  Within X A ∧ Free Even A ∧ Reads X A

theorem test (u : Within X A) (v : Zero X F) : Null A F :=
  fun x e => v x (u x e)

theorem compare (u : Within X A) (f : Free Even A) (q : Reads X B) :
    A.length≤B.length :=
  TraceRooted.localCompare (TraceCode.linear n) f fun _ p z => test u (q _ p z)

end Ternary.IbisRegion
