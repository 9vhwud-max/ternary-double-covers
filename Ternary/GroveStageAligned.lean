import Ternary.GroveStageShort

/-! A slot index identifies the same original zone in two rows. -/
namespace Ternary.GroveStage
open Cycle Lift
set_option maxHeartbeats 9560000
set_option maxRecDepth 9566

open Greyshrike (glue glue_hit)
open ForkBoard (Floor tensor prod)
open ForkCells (rect)
variable {α β γ δ : Type} {m n k r : Nat} {R P Q S : Floor}
open GroveSeed (Slice)
open GroveLabels (Shift Match column)
open ForkSeat (Seat boxes)
open ForkLetters (Clears Good)
open ForkChart (Trade)
open ForkProof (Room)
variable {F A : Nat} {s : R.Key → Nat} {f : P.Key → Nat}
  {L : List (Slice R P)}
open GroveSum (embed)
open GrovePath (Entry Sound body Move active quiet)
open GroveClass (Row)
variable {D : Room k F} {Z : List D.board.Key} {H : List (Slice D.board P)}
  {x y : P.Key} {E : Entry P}
def Aligned (f : P.Key → Nat) (C : P.Key → Entry P) :=
  ∀ x y : P.Key, ∀ i : Nat, ∀ p q : Seat P,
    (C x).slots[i]?=some p → (C y).slots[i]?=some q →
    ∀ z, z∈p.zone → z∈q.zone → f x=f y → x=y

theorem read {i : Nat} {p : Seat P} (u : Row D Z H x E)
    (t : E.slots[i]?=some p) :
    ∃ e∈H, x=e.key D.root ∧ ∃ a : Seat D.board, D.seats[i]?=some a ∧ p=embed e a := by
  rcases u with ⟨_,rfl⟩|⟨e,l,rfl,rfl⟩
  · simp [quiet] at t
  refine ⟨e,l,rfl,?_⟩
  change (D.seats.map (embed e))[i]?=some p at t
  rw [List.getElem?_map] at t
  cases k : D.seats[i]? with
  | none => simp [k] at t
  | some a =>
    simp [k] at t
    exact ⟨a,rfl,t.symm⟩

theorem aligned {C : P.Key → Entry P} (h : Match D.signal f H)
    (u : ∀ x, Row D Z H x (C x)) : Aligned f C := by
  intro x y i p q m n z a b r
  obtain ⟨e,j,rfl,t,w,rfl⟩ := read (u _) m
  obtain ⟨e',j',rfl,t',w',rfl⟩ := read (u _) n
  have l := Option.some.inj (w.symm.trans w')
  subst t'
  obtain ⟨i₁,v₁,rfl⟩ := List.mem_map.mp a
  obtain ⟨i₂,v₂,eq⟩ := List.mem_map.mp b
  have good := D.good t (List.mem_of_getElem? w)
  have g := GroveRule.decode D.clear h good j j' v₁ v₂ eq.symm r
  rw [g.1]

end Ternary.GroveStage
