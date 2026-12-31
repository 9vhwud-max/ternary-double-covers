import Ternary.DeltaFieldStep

/-! Close a row and start the next level. -/
namespace Ternary.DeltaGraft
open Cycle Lift
set_option maxHeartbeats 10090000
set_option maxRecDepth 10096

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
open DeltaShift (Fits Pivot row both decideAt)
variable {a : P.Key} {g : P.Key → Box P.d}
open DeltaUnits (stair old fresh)
variable {f : P.Key → Nat} {p : Seat P}
open DeltaEntry (split)
open DeltaBeam (Regular signal)
variable {U V : List (Seat P)}
open DeltaMaps (card)
open DeltaField (Row)
def Tree (h : Nat) :=
  ∃ (P : Floor) (a : P.Key) (f : P.Key → Nat) (U : List (Seat P)),
    Pivot P a ∧ Clears f a ∧ (∀ z, f z≤h) ∧ (∀ p∈U, Regular f h p) ∧
    Closed (P.box a) (boxes U) ∧ U.length=2^h ∧ P.d+1=2^h

theorem start (x : Tree h) : Row h (2^h) 0 := by
  obtain ⟨P,a,f,U,r,s,t,v,c,l,m⟩ := x
  refine ⟨P,a,f,U,[],⟨r,s,fun z => Nat.le_succ_of_le (t z),v,?_,?_⟩,l,rfl,m⟩
  · simp
  simpa [boxes] using c

theorem finish (x : Row h 0 (2^(h+1))) : Tree (h+1) := by
  obtain ⟨P,a,f,U,V,t,r,s,m⟩ := x
  have v := List.eq_nil_of_length_eq_zero r
  subst U
  exact ⟨P,a,f,V,t.pivot,t.clear,t.small,t.after,t.trade,s,by simpa using m⟩

end Ternary.DeltaGraft
