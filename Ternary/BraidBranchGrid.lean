import Ternary.BraidBranchSum

/-! Summing row by row over all independent child keys. -/
namespace Ternary.BraidBranch
open Cycle Lift
set_option maxHeartbeats 9670000
set_option maxRecDepth 9676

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
theorem rectSum (h : α × β → Nat) (U : List α) (V : List β) :
    sumAt h (rect U V)=sumAt (fun a => sumAt (fun b => h (a,b)) V) U := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rw [ForkCells.cons,GroveReady.cons,←ih]
    simp only [sumAt,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem lower (h : (tensor P Q).Key → Nat) (l : P.Key → Nat)
    (e : ∀ a, Q.keys.length*l a≤sumAt (fun b => h (a,b)) Q.keys) :
    Q.keys.length*sumAt l P.keys≤sumAt h (tensor P Q).keys := by
  change _≤sumAt (α:=P.Key × Q.Key) h (rect P.keys Q.keys)
  apply Nat.le_trans _ (Nat.le_of_eq (rectSum (α:=P.Key) (β:=Q.Key) h P.keys Q.keys).symm)
  rw [←scale]
  exact mono (fun a _ => e a)

end Ternary.BraidBranch
