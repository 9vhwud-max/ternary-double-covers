import Ternary.SorrelChamberLock

/-! Two orders in every nonempty chamber. -/
namespace Ternary.SorrelCensus
open Cycle Lift
set_option maxHeartbeats 13900000
set_option maxRecDepth 13906

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
open SorrelTags (Sep)
open SorrelPairs (word label Slot)
open SorrelDoubleton (alphabet)

variable {f g k : α → β → Rat} {V : List β}
open SorrelCollision (meeting)
open SorrelChamber (stub weight ticket)
variable [DecidableEq ι]
omit [DecidableEq ι] in
theorem flip (r : Rat) (w : Code ι α) (e : ι×ι) :
    stub r w e.swap=stub r w e := by
  funext i t
  cases t <;> simp only [stub,Prod.fst_swap,Prod.snd_swap,ticket] <;> grind

theorem unique (h : Sep I w L) (t : e∈pairs L) (s : q∈pairs L)
    {v : List Slot} (len : v.length=I.length) (r : Rat)
    (a : across (stub r w e) I v≠0) (b : across (stub r w q) I v≠0) :
    q=e ∨ q=e.swap := by
  have m := SorrelChamber.lock h t s len r a b
  have n := SorrelChamber.lock h t (SorrelRows.flip s) len r a
    (by rw [flip]; exact b)
  have c := (good s).2.2
  rcases m with l|l <;> rcases n with k|k
  · exact False.elim (c (l.trans k.symm))
  · exact Or.inl (Prod.ext l k)
  · exact Or.inr (Prod.ext l k)
  exact False.elim (c (l.trans k.symm))

end Ternary.SorrelCensus
