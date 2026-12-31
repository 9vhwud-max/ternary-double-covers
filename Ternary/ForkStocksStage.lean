import Ternary.ForkBudgetInvariant

/-! Bookkeeping during sequential substitution on independent coordinates. -/
namespace Ternary.ForkStocks
open Cycle Lift
set_option maxHeartbeats 9320000
set_option maxRecDepth 9326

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
structure Stage (a : P.Key) (f : P.Key → Nat) (U W : List (Seat P)) : Prop where
  clears : Clears f a
  pending : ∀ p∈U, Modular f p
  done : ∀ p∈W, Good f p
  closed : Closed (P.box a) (boxes (U++W))

def Stock (n w : Nat) := ∃ P : Floor, ∃ a : P.Key, ∃ f : P.Key → Nat,
  ∃ W : List (Seat P), Stage a f [] W ∧ W.length=n ∧ weight W=w

theorem finish (h : Stage a f [] W) : Stock W.length (weight W) :=
  ⟨P,a,f,W,h,rfl,rfl⟩

theorem idle (P : Floor) (a : P.Key) (f : P.Key → Nat) (h : Clears f a)
    (u : P.keys=[a]) : Stage a f [] [atKey P a] := by
  refine ⟨h,by simp,?_,?_⟩
  · simpa only [List.mem_singleton,forall_eq] using (ForkLetters.single (P:=P) a f h).1
  have n := P.len
  rw [u,List.length_singleton] at n
  refine ⟨[],n,?_⟩
  intro x
  have e := P.tile x
  rw [u,List.map_singleton,Greyshrike.tally_one] at e
  change hit (P.box a) x+tally [P.box a] x+2*tally [] x=2
  rw [Greyshrike.tally_one,e]
  rfl

end Ternary.ForkStocks
