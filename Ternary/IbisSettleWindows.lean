import Ternary.IbisWideStep

/-! Actual windows with optional ternary letters. -/
namespace Ternary.IbisSettle
open Cycle Lift
set_option maxHeartbeats 10870000
set_option maxRecDepth 10876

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
abbrev Win (n : Nat) := Word (Option (Fin 3)) n

def oddStars : {n : Nat} → Win n → Bool
  | 0, _ => false
  | _+1, w => match w.1 with
    | none => !oddStars w.2
    | some _ => oddStars w.2

def read : {n : Nat} → Set n → Win n → Bool
  | 0, X, _ => X IbisWide.origin
  | _+1, P, w => match w.1 with
    | none => read (part P 0) w.2 ^^ read (part P 1) w.2 ^^ read (part P 2) w.2
    | some a => read (part P a) w.2

theorem fixed (P : Set (n+1)) (a : Fin 3) (w : Win n) :
    read P (some a,w)=read (part P a) w := rfl

end Ternary.IbisSettle
