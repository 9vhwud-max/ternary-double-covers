import Ternary.SorrelHammingBudget

/-! The deterministic meaning of a low conditional charge. -/
namespace Ternary.SorrelWitnesses
open Cycle Lift
set_option maxHeartbeats 15390000
set_option maxRecDepth 15396

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
open SorrelMany (energy priceTag)
open SorrelRare (LowCost)
open SorrelBroad (heavy)
open SorrelDemandSet (fresh joint)
open SorrelShiftLoss (pairs)
open SorrelAllFace (Escape)
open SorrelSmallBody (own)
variable {P : List (Point n)} {y : Point n}
open SorrelPatchWord (past)
open SorrelTotals (Trail)

open SorrelBridgeSet (limit)
open SorrelSafe (risks)
variable {L : List (Box n)} {Q : List (Point n)} {t : Nat}
open SorrelSeed (draw)
open SorrelFaceHit (Budget bill)
variable {f : List (Point n) → Point n → Rat}
open SorrelPrescribe (keep)
open SorrelCodebook (fee mask)
open SorrelHamming (narrow test)
theorem escape (p : test A m j P y<1) (q : u∈own A y) :
    singles u<m ∧ Escape (narrow A m P) j u := by
  let K := pairs (narrow A m P)
  have e (i : Box n × Box n) : 0≤poor A (mask i) j y := SorrelCounted.positive A (mask i) j y
  have t : 0≤risks A K mask (fun _ => j) y := SorrelSum.nonneg (fun i _ => e i)
  have a := SorrelBroad.positive A m y
  obtain ⟨d,s⟩ := SorrelSmallBody.mem.mp q
  change heavy A m y+risks A K mask (fun _ => j) y<1 at p
  refine ⟨SorrelBroad.small (by grind) d s,?_⟩
  intro b g c h
  have l : (b,c)∈K := SorrelShiftLoss.mem.mpr ⟨g,h⟩
  have w : poor A (mask (b,c)) j y≤risks A K mask (fun _ => j) y :=
    SorrelCore.entry l e
  exact SorrelBroad.enough (x:=mask (b,c)) (j:=j) (by grind) d s

end Ternary.SorrelWitnesses
