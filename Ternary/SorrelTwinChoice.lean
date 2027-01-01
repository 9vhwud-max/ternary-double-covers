import Ternary.SorrelTwinFubini

/-! Selecting a list of the prescribed length. -/
namespace Ternary.SorrelTwin
open Cycle Lift
set_option maxHeartbeats 15310000
set_option maxRecDepth 15316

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
theorem cap (t : Nat) (f : List (Point n) → Rat) (q : ∀ P, P.length=t → f P≤a) :
    draw t f≤a := by
  exact Rat.le_trans (SorrelSeed.mono (g:=fun _ => a) q)
    (by rw [SorrelSeed.constant]; exact Rat.le_refl)

theorem find (t : Nat) (f : List (Point n) → Rat) (q : draw t f<a) :
    ∃ P, P.length=t ∧ f P<a := by
  by_cases h : ∃ P, P.length=t ∧ f P<a
  · exact h
  have s (P : List (Point n)) (p : P.length=t) : a≤f P := by
    apply Rat.not_lt.mp
    intro v
    exact h ⟨P,p,v⟩
  have z := SorrelSeed.mono (f:=fun _ => a) s
  rw [SorrelSeed.constant] at z
  exact False.elim (Rat.not_le.mpr q z)

end Ternary.SorrelTwin
