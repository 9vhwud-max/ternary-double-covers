import Ternary.DeltaChildTrade

/-! The two adjacent depths carried by a partially split row. -/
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
structure Mixed (a : P.Key) (f : P.Key → Nat) (U V : List (Seat P)) (h : Nat) : Prop where
  pivot : Pivot P a
  clear : Clears f a
  small : ∀ z, f z≤h+1
  before : ∀ p∈U, Regular f h p
  after : ∀ p∈V, Regular f (h+1) p
  trade : Closed (P.box a) (boxes U++boxes V)

def Row (h n k : Nat) :=
  ∃ (P : Floor) (a : P.Key) (f : P.Key → Nat) (U V : List (Seat P)),
    Mixed a f U V h ∧ U.length=n ∧ V.length=k ∧ P.d+1=n+k

theorem splitOne (u : Fits P g) (e : g a=p.live) (t : Mixed a f (p::U) V h) :
    Mixed (P:=stair P g u) (old u a) (signal u f h) (card u U)
      (DeltaChild.next u p e V) h :=
  ⟨DeltaUnits.pivot u t.pivot,DeltaBeam.clear u h t.clear,DeltaBeam.bound u t.small,
    DeltaMaps.retained u h (fun z b => t.before z (List.mem_cons_of_mem _ b)),
    DeltaChild.quality u e (t.before p (by simp)) t.after,
    DeltaChild.trade u e t.trade⟩

end Ternary.DeltaField
