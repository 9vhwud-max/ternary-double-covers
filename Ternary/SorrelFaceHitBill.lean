import Ternary.SorrelTwinChoice

/-! The charge at one point can see every other point. -/
namespace Ternary.SorrelFaceHit
open Cycle Lift
set_option maxHeartbeats 15320000
set_option maxRecDepth 15326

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
def bill (f : List (Point n) → Point n → Rat) :
    List (Point n) → List (Point n) → Rat
  | _,[] => 0
  | Q,y::P => f (Q++P) y + bill f (y::Q) P

def Budget (f : List (Point n) → Point n → Rat) (r : Nat) (a : Rat) :=
  ∀ P, P.length≤r → avg (f P)≤a

theorem head {f : List (Point n) → Point n → Rat} (h : Budget f r a)
    (q : Q.length+t≤r) :
    avg (fun y => draw t (fun P => f (Q++P) y))≤a := by
  rw [SorrelTwin.swap t (fun y P => f (Q++P) y)]
  apply SorrelTwin.cap
  intro P e
  exact h _ (by rw [List.length_append,e];exact q)

end Ternary.SorrelFaceHit
