import Ternary.DeltaFieldState

/-! Split one remaining old seat, without duplicating its zone. -/
namespace Ternary.DeltaField
open Cycle Lift
set_option maxHeartbeats 10080000
set_option maxRecDepth 10086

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
theorem step (v : Row h (n+1) k) : Row h n (k+2) := by
  obtain ⟨P,a,f,U,V,t,r,s,m⟩ := v
  cases U with
  | nil => simp at r
  | cons p L =>
    obtain ⟨g,e,u⟩ := t.pivot p.live
    refine ⟨_,_,_,_,_,splitOne u e t,?_,?_,?_⟩
    · rw [DeltaMaps.length]
      exact Nat.succ.inj r
    · rw [DeltaChild.size,s]
    change P.d+1+1=_
    omega

theorem run (t : Row h n k) : Row h 0 (k+2*n) := by
  induction n generalizing k with
  | zero => simpa using t
  | succ n ih =>
    have z := ih (step t)
    rwa [show k+2*(n+1)=k+2+2*n by omega]

end Ternary.DeltaField
