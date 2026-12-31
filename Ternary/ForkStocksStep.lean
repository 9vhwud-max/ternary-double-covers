import Ternary.ForkStocksStage

/-! One pending seat becomes a row of good seats. -/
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
theorem step (h : Stage a f (p::U) W) (v : Stage b g [] V) :
    Stage (P:=tensor P Q) (a,b) (digit f g p.zone.length)
      (liftAt (Q:=Q) U b) (expand W p V b) := by
  have k := h.pending p (by simp)
  refine ⟨ForkLetters.origin h.clears v.clears (ForkTrail.positive p),
    ForkRoutes.wait ?_ v.clears _,ForkRoutes.grow h.done k v.clears v.done,
    ForkBudget.graft h.closed v.closed⟩
  intro q j
  exact h.pending q (List.mem_cons_of_mem _ j)

theorem start (h : Clears f a) (u : ∀ p∈U, Modular f p)
    (k : Closed (P.box a) (boxes U)) : Stage a f U [] := by
  exact ⟨h,u,by simp,by simpa using k⟩

end Ternary.ForkStocks
