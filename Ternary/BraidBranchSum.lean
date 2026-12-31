import Ternary.BraidSitesAlign

/-! Monotonicity and scalar multiplication for finite list sums. -/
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
theorem mono {h l : α → Nat} {U : List α} (u : ∀ x∈U, h x≤l x) :
    sumAt h U≤sumAt l U := by
  induction U with
  | nil => exact Nat.le_refl 0
  | cons a U ih =>
    rw [GroveReady.cons,GroveReady.cons]
    exact Nat.add_le_add (u _ (by simp)) (ih (fun _ m => u _ (List.mem_cons_of_mem _ m)))

theorem scale (c : Nat) (h : α → Nat) (U : List α) :
    sumAt (fun x => c*h x) U=c*sumAt h U := by
  induction U with
  | nil => simp [sumAt]
  | cons a U ih => rw [GroveReady.cons,GroveReady.cons,ih,Nat.mul_add]

theorem shift {c : Nat} {h l : α → Nat} {U : List α}
    (u : ∀ x, h x=c+l x) :
    sumAt h U=c*U.length+sumAt l U := by
  induction U with
  | nil => simp [sumAt]
  | cons a U ih =>
    rw [GroveReady.cons,GroveReady.cons,u,ih,List.length_cons,Nat.mul_succ]
    omega

end Ternary.BraidBranch
