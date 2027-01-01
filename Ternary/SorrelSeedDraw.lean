import Ternary.SorrelCutoffAvoid

/-! The finite average over an ordered sample. -/
namespace Ternary.SorrelSeed
open Cycle Lift
set_option maxHeartbeats 15300000
set_option maxRecDepth 15306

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
def draw (t : Nat) (f : List (Point n) → Rat) : Rat :=
  match t with
  | 0 => f []
  | t+1 => avg (fun y => draw t (fun P => f (y::P)))

theorem constant (t : Nat) (a : Rat) : draw (n:=n) t (fun _ => a)=a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [draw]
    simp only [ih,SorrelProfile.constant]

theorem mono {f g : List (Point n) → Rat} (p : ∀ P, P.length=t → f P≤g P) :
    draw t f≤draw t g := by
  induction t generalizing f g with
  | zero => exact p [] rfl
  | succ t ih =>
    rw [draw,draw]
    apply SorrelProfile.mono
    intro y
    exact ih (fun P e => p (y::P) (by simp [e]))

end Ternary.SorrelSeed
