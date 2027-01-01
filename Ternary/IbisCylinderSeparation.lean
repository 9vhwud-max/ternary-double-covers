import Ternary.IbisCylinderEntry

/-! Tight total costs preclude every shared mark. -/
namespace Ternary.IbisCylinder
open Cycle Lift
set_option maxHeartbeats 11050000
set_option maxRecDepth 11056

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
open IbisFour (dim Supported)

open TracePoint (point pair)
variable {g q : Box n} {L M : List (Box n)}
open IbisBound (sig)
open TraceStar (Loose)
open IbisWhole (shade)
theorem debit {B : List (Win n)} {w : Win n} (h : w∈B) (a : read X w=true) (b : read Y w=true) :
    0<both X Y B := by
  induction B with
  | nil => contradiction
  | cons v B ih =>
    change 0<(if read X v && read Y v then 1 else 0)+both X Y B
    rcases List.mem_cons.mp h with rfl|t
    · simp [a,b]; omega
    have u := ih t
    omega

theorem peel {w : Win n} (e : E (shade (g::L))+O (shade (g::L))=(g::L).length*2^n)
    (a : read (sig g) w=true) : read (shade L) w=false := by
  have p := account (sig g) (shade L) (windows n)
  rw [←IbisWhole.cons,total,total,total,e,IbisProjection.tailCost e,
    IbisExterior.cost,List.length_cons,Nat.succ_mul L.length] at p
  cases b : read (shade L) w with
  | false => rfl
  | true =>
    have u := debit (IbisWindow.all w) a b
    omega

end Ternary.IbisCylinder
