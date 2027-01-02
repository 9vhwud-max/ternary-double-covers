import Ternary.NemesiaEncodeShorten

/-! A proper side has one or two accepted trits. -/
namespace Ternary.NemesiaEncode
open Cycle Lift
set_option maxHeartbeats 20740000
set_option maxRecDepth 20746

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel

theorem side_count (s : Side) :
    s.hit 0+s.hit 1+s.hit 2=1 ∨ s.hit 0+s.hit 1+s.hit 2=2 := by
  cases s with
  | one t =>
    exact Or.inl ((show ∀ t : Fin 3,
      (Side.one t).hit 0+(Side.one t).hit 1+(Side.one t).hit 2=1 from by decide) t)
  | omitOne t =>
    exact Or.inr ((show ∀ t : Fin 3,
      (Side.omitOne t).hit 0+(Side.omitOne t).hit 1+(Side.omitOne t).hit 2=2 from by decide) t)

end Ternary.NemesiaEncode
