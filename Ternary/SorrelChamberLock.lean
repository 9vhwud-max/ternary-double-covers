import Ternary.SorrelChamberPrices

/-! What two simultaneous pair tickets force. -/
namespace Ternary.SorrelChamber
open Cycle Lift
set_option maxHeartbeats 13890000
set_option maxRecDepth 13896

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
theorem stop (q : Rat) (u v y z : Letter) (t : Slot)
    (a : ticket q u v t≠0) (b : ticket q y z t≠0) : ¬Apart u v y := by
  cases t with
  | none =>
    simp only [ticket] at a
    by_cases h : u=v
    · intro c; exact c.1 h
    exact False.elim (a (ite_eq_right h))
  | some t =>
    simp only [ticket] at a b
    have h : t≠u ∧ t≠v := Classical.byContradiction fun h => a (ite_eq_right h)
    have k : t≠y ∧ t≠z := Classical.byContradiction fun k => b (ite_eq_right k)
    exact TraceCross.noThird h.1 h.2 k.1

def stub (a : Rat) (w : Code ι α) (e : ι×ι) (i : α) :=
  ticket a (w e.1 i) (w e.2 i)

variable [DecidableEq ι]

theorem lock (h : Sep I w L) (t : e∈pairs L) (s : q∈pairs L)
    {v : List Slot} (len : v.length=I.length) (r : Rat)
    (a : across (stub r w e) I v≠0) (b : across (stub r w q) I v≠0) :
    q.1=e.1 ∨ q.1=e.2 := by
  obtain ⟨u,y,p⟩ := good t
  by_cases k : q.1=e.1
  · exact Or.inl k
  right
  apply Classical.byContradiction
  intro m
  obtain ⟨i,l,d⟩ := h _ u _ y _ (good s).1 p (Ne.symm k) (Ne.symm m)
  obtain ⟨z,j,g,_⟩ := meeting len a b b l
  exact stop r _ _ _ _ z j g d

end Ternary.SorrelChamber
