import Ternary.IbisWindowEnumerate

/-! Exact count identities for fixed heads and the star layer. -/
namespace Ternary.IbisWindow
open Cycle Lift
set_option maxHeartbeats 10880000
set_option maxRecDepth 10886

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
def charge (d : Bool) (X : Set n) (w : Win n) : Nat :=
  if (oddStars w == d) && read X w then 1 else 0

def cost (d : Bool) (X : Set n) (B : List (Win n)) :=
  (B.map (charge d X)).sum

theorem append (d : Bool) (X : Set n) (B C : List (Win n)) :
    cost d X (B++C)=cost d X B+cost d X C := by
  simp only [cost,List.map_append,List.sum_append]

theorem fixed (d : Bool) (P : Set (n+1)) (a : Fin 3) (B : List (Win n)) :
    cost d P (front (some a) B)=cost d (part P a) B := by
  simp only [cost,front,List.map_map]
  rfl

theorem star (d : Bool) (P : Set (n+1)) (B : List (Win n)) :
    cost d P (front none B)=cost (!d) (trace P) B := by
  have e (w : Win n) : charge d P (push none w)=charge (!d) (trace P) w := by
    change (if ((!oddStars w) == d) && read P (none,w) then 1 else 0)=_
    rw [IbisSettle.star,charge]
    cases d <;> cases oddStars w <;> rfl
  induction B with
  | nil => rfl
  | cons w B ih =>
    change charge d P (push none w)+cost d P (front none B)=
      charge (!d) (trace P) w+cost (!d) (trace P) B
    rw [e,ih]

end Ternary.IbisWindow
