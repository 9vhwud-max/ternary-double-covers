import Ternary.SorrelShiftLossCapacity

/-! A new point escaping all earlier owner pairs. -/
namespace Ternary.SorrelAllFace
open Cycle Lift
set_option maxHeartbeats 15200000
set_option maxRecDepth 15206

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
def Escape (L : List (Box n)) (j : Nat) (b : Box n) :=
  ∀ u∈L, ∀ v∈L, j<fresh u v b

theorem avoid (h : Double A) (c : LowCost A m) (L : List (Box n))
    (s : L.length≤2*2^r) (q : ∀ b∈L, singles b<m)
    (w : k+2*m≤n+2) (p : 2*r+j+5≤stages k) :
    ∃ y, ∀ b∈A, hit b y=1 → singles b<m ∧ Escape L j b := by
  let X (e : Box n × Box n) := joint e.1 e.2
  have t (e : Box n × Box n) (a : e∈pairs L) :
      j+(2*r+2)+3≤stages (count (X e)) := by
    obtain ⟨u,v⟩ := e
    have g := SorrelShiftLoss.mem.mp a
    have f := SorrelDemandSet.fits (q u g.1) (q v g.2) w
    exact Nat.le_trans (by omega : j+(2*r+2)+3≤stages k) (SorrelShiftLoss.stagesMono f)
  obtain ⟨y,z⟩ := SorrelMix.owners h c (pairs L) X (fun _ => j) (SorrelShiftLoss.twice L s) t
  exact ⟨y,fun b l r => ⟨(z b l r).1,fun u i v k =>
    (z b l r).2 (u,v) (SorrelShiftLoss.mem.mpr ⟨i,k⟩)⟩⟩

end Ternary.SorrelAllFace
