import Ternary.IbisSliceTrace

/-! The two odd-intersection window counts by a four-branch recursion. -/
namespace Ternary.IbisWide
open Cycle Lift
set_option maxHeartbeats 10860000
set_option maxRecDepth 10866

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
def origin : Pt 0 := fun i => Fin.elim0 i

def wt : {n : Nat} → Bool → Set n → Nat
  | 0, b, X => if X origin && !b then 1 else 0
  | _+1, b, P => wt b (part P 0)+wt b (part P 1)+wt b (part P 2)+wt (!b) (trace P)

def E (X : Set n) := wt false X
def O (X : Set n) := wt true X

theorem even (P : Set (n+1)) :
    E P=E (part P 0)+E (part P 1)+E (part P 2)+O (trace P) := rfl

theorem odd (P : Set (n+1)) :
    O P=O (part P 0)+O (part P 1)+O (part P 2)+E (trace P) := rfl

theorem base (X : Set 0) : E X=(if X origin then 1 else 0) ∧ O X=0 := by
  simp [E,O,wt]

end Ternary.IbisWide
