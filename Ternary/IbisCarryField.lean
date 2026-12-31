import Ternary.IbisCarrySplit

/-! Lifting a field to two of the three layers. -/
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
def send (a : Fin 3) (F : Set n) (z : Pt (n+1)) :=
  if z 0=a then false else F (rest z)

@[simp] theorem same (a : Fin 3) (F : Set n) (x : Pt n) :
    send a F (grow a x)=false := by simp [send]

theorem other (t : b≠a) (F : Set n) (x : Pt n) :
    send a F (grow b x)=F x := by simp [send,t]

theorem even (a : Fin 3) (p : Even F) : Even (send a F) := by
  intro z i
  cases i using Fin.cases with
  | zero =>
    simp only [send,head,TraceLine.here]
    exact (show ∀ a : Fin 3, ∀ v : Bool,
      ((if 0=a then false else v) ^^ (if 1=a then false else v) ^^
       (if 2=a then false else v))=false by decide) _ _
  | succ i =>
    simp only [send,first,shift]
    by_cases k : z 0=a
    · simp [k]
    simpa only [ite_eq_right k] using p (rest z) i

end Ternary.IbisCarry
