import Ternary.DeltaEntryCarry

/-! One more cell suffices for either one of the two new retilings. -/
namespace Ternary.DeltaEntry
open Cycle Lift
set_option maxHeartbeats 10030000
set_option maxRecDepth 10036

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
theorem extend {V : List (Box n)} {p : Box n} (u : Extract V p) (b : Bool) :
    Extract (add extra p::layer main V) (add (child b) p) := by
  obtain ⟨W,e,t⟩ := u
  refine ⟨add (flip (child b)) p::layer main W,?_,?_⟩
  · simp only [List.length_cons,DeltaRoots.length]
    omega
  rintro ⟨i,x⟩
  change hit (add extra p) (i,x)+tally (layer main V) (i,x)=
    hit (add (child b) p) (i,x)+(hit (add (flip (child b)) p) (i,x)+
      tally (layer main W) (i,x))
  erw [DeltaRoots.count,DeltaRoots.count,DeltaRoots.read,DeltaRoots.read,DeltaRoots.read,
    t,Nat.mul_add]
  have f := congrArg (fun z => z*hit p x) (DeltaRoots.slice b i)
  simp only [Nat.add_mul] at f
  omega

def split (u : Fits P g) (p : Seat P) (e : g a=p.live) (b : Bool) :
    Seat (stair P g u) where
  live := add (child b) p.live
  zone := fresh u a::p.zone.map (old u)
  distinct := List.nodup_cons.mpr ⟨DeltaUnits.clash u _ _,DeltaUnits.distinct u p.distinct⟩
  cut := by
    rw [List.map_cons,DeltaUnits.rows,DeltaUnits.openCell,e]
    exact extend p.cut b

end Ternary.DeltaEntry
