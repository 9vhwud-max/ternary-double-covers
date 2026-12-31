import Ternary.DeltaScoreRoom

/-! Transfer from a single adaptive row to a uniform power bound. -/
namespace Ternary.DeltaScore
open Cycle Lift
set_option maxHeartbeats 10100000
set_option maxRecDepth 10106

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
theorem enough (h : Nat) : h+1≤2^h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [Nat.pow_succ]
    omega

theorem rate {p q : Nat} (u : 1≤h)
    (e : (2*2^(h+1)*(h+2))^p≤(2^h)^q) : ReefProof.Rate p q := by
  obtain ⟨D⟩ := room (h+1)
  have j := enough h
  exact ReefProof.sufficient D (A:=2^h) (by omega)
    (by rw [Nat.pow_succ,Nat.mul_comm]) (enough (h+1)) e

end Ternary.DeltaScore
