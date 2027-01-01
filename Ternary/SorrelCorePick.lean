import Ternary.SorrelExtremeAverage

/-! A point beating the unit threshold. -/
namespace Ternary.SorrelCore
open Cycle Lift
set_option maxHeartbeats 14980000
set_option maxRecDepth 14986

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
theorem entry {L : List ι} {f : ι → Rat} {i : ι} (s : i∈L)
    (p : ∀ j, 0≤f j) : f i≤tot L f := by
  induction L with
  | nil => cases s
  | cons j L ih =>
    rw [SorrelSum.cons]
    have q := p j
    have t := SorrelSum.nonneg (L:=L) (f:=f) (fun i _ => p i)
    rcases List.mem_cons.mp s with z|z
    · rw [z]; grind
    have v := ih z
    grind

theorem choose {f : Point n → Rat} (p : avg f<1) :
    ∃ y, f y<1 := by
  apply Classical.byContradiction
  intro z
  have q (y : Point n) : 1≤f y := by
    by_cases t : 1≤f y
    · exact t
    exact False.elim (z ⟨y,Rat.not_le.mp t⟩)
  have h := SorrelProfile.mono q
  rw [SorrelProfile.constant] at h
  grind

end Ternary.SorrelCore
