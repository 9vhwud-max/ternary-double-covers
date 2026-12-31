import Ternary.ForkProofClip

/-! A closed fork with k continuing seats and arbitrary other terminal outputs. -/
namespace Ternary.ForkProof
open Cycle Lift
set_option maxHeartbeats 9380000
set_option maxRecDepth 9386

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

open ForkLetters (Clears Good Modular)
open ForkStocks (Stage Stock)
variable {a : P.Key} {f : P.Key → Nat} {R k F : Nat}
structure Room (k F : Nat) where
  board : Floor
  root : board.Key
  signal : board.Key → Nat
  seats : List (Seat board)
  rest : List (Box board.d)
  arity : seats.length=k
  clear : Clears signal root
  limited : ∀ x, signal x<F
  good : ∀ p∈seats, Good signal p
  closed : Closed (board.box root) (boxes seats++rest)

theorem room {W : List (Seat P)} (s : Stage a f [] W) (h : 2*k≤W.length)
    (q : 2*weight W≤(R+1)*W.length) (m : 0<R) :
    ∃ D : Room k (4*R+1), D.seats.length+D.rest.length=W.length := by
  obtain ⟨A,B,l,u,v⟩ := ForkUnit.portion (ForkUnit.enough h q)
  have cl : Closed (P.box a) (boxes A++boxes B) := by
    rw [←ForkSeat.lists]
    exact ForkOffer.exchange (S:=boxes W) s.closed (u.map Seat.live).length_eq (ForkUnit.cost u)
  have g : ∀ p∈A, Good (clip f R) p := by
    intro p t
    exact save (s.done p (v p t).1) (v p t).2
  refine ⟨⟨P,a,clip f R,A,boxes B,l,origin s.clears m,bound f R,g,cl⟩,?_⟩
  change A.length+(boxes B).length=_
  rw [ForkSeat.count,←List.length_append,u.length_eq]

end Ternary.ForkProof
