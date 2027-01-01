import Ternary.SorrelPairsColumn

/-! Each pair signature has only the two ordered presentations. -/
namespace Ternary.SorrelPairs
open Cycle Lift
set_option maxHeartbeats 13800000
set_option maxRecDepth 13806

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable [DecidableEq ι] {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
theorem endpoint (h : Sep I w L) (t : e∈pairs L) (s : q∈pairs L)
    (v : word I w e=word I w q) : q.1=e.1 ∨ q.1=e.2 := by
  obtain ⟨a,b,c⟩ := good t
  by_cases r : q.1=e.1
  · exact Or.inl r
  right
  apply Classical.byContradiction
  intro f
  obtain ⟨i,l,g⟩ := h _ a _ b _ (good s).1 c (Ne.symm r) (Ne.symm f)
  exact apart _ _ _ _ g.1 g.2.1 g.2.2 (take v i l)

theorem unique (h : Sep I w L) (t : e∈pairs L) (s : q∈pairs L)
    (v : word I w e=word I w q) : q=e ∨ q=e.swap := by
  have a := endpoint h t s v
  have b := endpoint h t (SorrelRows.flip s) (v.trans (swapWord I w q).symm)
  have c := (good s).2.2
  rcases a with l|l <;> rcases b with k|k
  · exact False.elim (c (l.trans k.symm))
  · exact Or.inl (Prod.ext l k)
  · exact Or.inr (Prod.ext l k)
  exact False.elim (c (l.trans k.symm))

end Ternary.SorrelPairs
