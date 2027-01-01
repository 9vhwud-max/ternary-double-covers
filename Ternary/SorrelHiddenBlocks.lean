import Ternary.SorrelTwinBlockMatch

/-! A lower bound for directed profile coverings. -/
namespace Ternary.SorrelHidden
open Cycle Lift
set_option maxHeartbeats 15270000
set_option maxRecDepth 15276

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
open HemlockWidth (profile)
open HemlockTeller (census occurs)
open HemlockMaps (patterns)
open SorrelTwinBlock (blank)
def Shields (A L : List (Box n)) (m j : Nat) :=
  ∀ b∈A, singles b<m → ∃ u∈L, fresh u u b≤j

theorem barrier (h : Double A) (c : LowCost A m) {L : List (Box n)}
    (t : ∀ b∈L, singles b<m) (w : k+m≤n+1) (p : r+j+3≤stages k)
    (s : Shields A L m j) : 2^r<L.length := by
  apply Nat.lt_of_not_ge
  intro l
  have q (b : Box n) (d : b∈L) : j+r+3≤stages (count (joint b b)) := by
    have a := t b d
    have e := SorrelTwinBlock.full b
    exact Nat.le_trans (show j+r+3≤stages k by omega)
      (SorrelShiftLoss.stagesMono (by omega))
  obtain ⟨y,q⟩ := SorrelMix.owners h c L (fun b => joint b b) (fun _ => j) l q
  obtain ⟨b,v⟩ := SorrelPatchWord.existsOwner h y
  obtain ⟨a,z⟩ := SorrelSmallBody.mem.mp v
  obtain ⟨u,v,d⟩ := s b a (q b a z).1
  exact Nat.not_lt_of_ge d ((q b a z).2 u v)

end Ternary.SorrelHidden
