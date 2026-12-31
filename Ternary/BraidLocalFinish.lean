import Ternary.BraidLocalStart

/-! All credit is realized once the queue is empty. -/
namespace Ternary.BraidLocal
open Cycle Lift
set_option maxHeartbeats 9690000
set_option maxRecDepth 9696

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
open BraidKeys (value Mean Credit)
theorem finish (a : Credit G n C) (h : ∀ x, (C x).slots.length≤0) :
    Mean n C :=
  Nat.le_trans a (BraidBranch.mono (fun x _ => Nat.le_of_eq (empty _ (h x) G)))

theorem unit (P : Floor) : Mean 1 (GrovePath.quiet P) := by
  unfold Mean
  have s : ∀ x∈P.keys, gain (GrovePath.quiet P x)=1 := fun _ _ => rfl
  exact Nat.le_of_eq (GroveReady.constant s).symm

end Ternary.BraidLocal
