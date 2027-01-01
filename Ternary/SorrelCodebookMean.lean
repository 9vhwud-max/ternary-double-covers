import Ternary.SorrelCodebookPrice

/-! The conditional mean against any legal list. -/
namespace Ternary.SorrelCodebook
open Cycle Lift
set_option maxHeartbeats 15370000
set_option maxRecDepth 15376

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
def mask (p : Box n × Box n) := joint p.1 p.2

def fee (A : List (Box n)) (m j : Nat) (L : List (Box n)) (y : Point n) :=
  heavy A m y+risks A (pairs L) mask (fun _ => j) y

theorem bound (h : Double A) (c : LowCost (A++A) m)
    (l : L.length≤2*2^r) (q : ∀ b∈L, singles b<m)
    (d : k+2*m≤n+2) (p : 2*r+j+6≤stages k) :
    avg (fee A m j L)≤half := by
  have z (e : Box n × Box n) (a : e∈pairs L) :
      j+(2*r+2)+4≤stages (count (mask e)) := by
    obtain ⟨u,v⟩ := e
    have g := SorrelShiftLoss.mem.mp a
    have b := SorrelDemandSet.fits (q u g.1) (q v g.2) d
    exact Nat.le_trans (by omega : j+(2*r+2)+4≤stages k) (SorrelShiftLoss.stagesMono b)
  have e := price h (pairs L) mask (fun _ => j) (SorrelShiftLoss.twice L l) z
  have b := SorrelCluster.light c
  unfold fee
  rw [SorrelProfile.plus]
  grind

end Ternary.SorrelCodebook
