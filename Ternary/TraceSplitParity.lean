import Ternary.TraceSplitCells

/-! Every all-pair indicator is line-even, and addition preserves this. -/
namespace Ternary.TraceSplit
open Cycle Lift
set_option maxHeartbeats 10260000
set_option maxRecDepth 10266

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
theorem even (p : Pt n) : Even (cell p) := by
  intro x t
  by_cases h : ∀ i, i≠t → x i≠p i
  · rw [atLetter h,atLetter h,atLetter h]
    exact (show ∀ v : Fin 3, (decide (0≠v) ^^ decide (1≠v) ^^ decide (2≠v))=false
      by decide) _
  have z (a : Fin 3) : ¬Hit p (TraceLine.set x t a) := by
    intro l; apply h
    intro i u
    have v := l i
    rw [there u] at v
    exact v
  rw [vacant (z 0),vacant (z 1),vacant (z 2)]
  rfl

theorem combine (p : Even F) (q : Even G) : Even (fun x => F x ^^ G x) := by
  intro x t
  exact (show ∀ a b c d e f : Bool, (a ^^ b ^^ c)=false →
    (d ^^ e ^^ f)=false → ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f))=false by decide)
    _ _ _ _ _ _ (p x t) (q x t)

end Ternary.TraceSplit
