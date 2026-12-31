import Ternary.ForkStocksStep

/-! Processing the entire queue, with the floor changing at every step. -/
namespace Ternary.ForkAdd
open Cycle Lift
set_option maxHeartbeats 9330000
set_option maxRecDepth 9336

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
open ForkBoard (Floor tensor prod)
open ForkCut (Extract)
open ForkSeat (Seat atKey cross boxes pair)
open ForkChart (Trade)
variable {P Q : Floor}
open ForkOffer (Closed)
open ForkTrail (weight)
open ForkLetters (Clears Good Modular digit)
variable {f : P.Key → Nat} {g : Q.Key → Nat} {b : Q.Key}
open ForkRoutes (liftAt expand)
variable {a : P.Key} {U W : List (Seat P)} {V : List (Seat Q)} {p : Seat P}
open ForkStocks (Stage Stock)
theorem run (v : Stage b g [] V) (n : Nat) (e : U.length=n) (h : Stage a f U W) :
    Stock (W.length+U.length*V.length) (weight W+weight U*weight V) := by
  induction n generalizing P with
  | zero =>
    have l : U=[] := List.eq_nil_of_length_eq_zero e
    subst U
    simpa only [List.length_nil,ForkTrail.zero,Nat.zero_mul,Nat.add_zero]
      using ForkStocks.finish h
  | succ n ih =>
    cases U with
    | nil => simp at e
    | cons p U =>
      have z : (liftAt (Q:=Q) U b).length=n := by
        rw [ForkRoutes.count]
        exact Nat.succ.inj e
      have t := ih z (ForkStocks.step h v)
      rw [ForkBudget.heads,ForkBudget.areas] at t
      exact t

theorem compose {n w : Nat} (u : Stage a f U []) (v : Stock n w) :
    Stock (U.length*n) (weight U*w) := by
  obtain ⟨Q,b,g,V,t,rfl,rfl⟩ := v
  simpa only [List.length_nil,ForkTrail.zero,Nat.zero_add] using
    run t U.length rfl u

end Ternary.ForkAdd
