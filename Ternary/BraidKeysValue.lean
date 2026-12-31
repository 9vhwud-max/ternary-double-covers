import Ternary.BraidBranchGrid

/-! Numerical credit for terminal outputs and future substitutions. -/
namespace Ternary.BraidKeys
open Cycle Lift
set_option maxHeartbeats 9680000
set_option maxRecDepth 9686

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
open ForkRoutes (liftAt)
open GrovePath (Entry Sound body Move)
open GroveStage (Short Aligned)
open GroveReady (sumAt)
open GroveBulk (Portal)
variable {α β : Type} {m n k r t F A : Nat} {P Q : Floor}
variable {x z : P.Key} {y w : Q.Key} {E : Entry P} {V : Entry Q}
  {p : Seat P} {U : List (Seat P)}
open BraidLine (fixed branch attach)
open BraidTree (gain)
variable {C : P.Key → Entry P} {D : Q.Key → Entry Q}
  {f : P.Key → Nat} {g : Q.Key → Nat} {G j : Nat}
open BraidSites (Small combine)
def value (G : Nat) (E : Entry P) := E.stop.length+G*E.slots.length

def Mean (G : Nat) (D : Q.Key → Entry Q) :=
  G*Q.keys.length≤sumAt (fun y => gain (D y)) Q.keys

def Credit (G n : Nat) (C : P.Key → Entry P) :=
  n*P.keys.length≤sumAt (fun x => value G (C x)) P.keys

theorem idle (h : E.slots=[]) (G : Nat) (y : Q.Key) (V : Entry Q) :
    value G (attach E y V)=value G E := by
  simp only [value,BraidTree.idle h,BraidField.length,h,List.length_nil]

theorem active (h : E.slots=p::U) (G : Nat) (y : Q.Key) (V : Entry Q) :
    value G (attach E y V)=E.stop.length+G*U.length+gain V := by
  rw [value,BraidTree.paying h,BraidField.length,h,List.length_cons,Nat.add_sub_cancel]
  omega

theorem step (h : E.slots=p::U) (G : Nat) :
    value G E=E.stop.length+G*U.length+G := by
  rw [value,h,List.length_cons,Nat.mul_succ,Nat.add_assoc]

end Ternary.BraidKeys
