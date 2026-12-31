import Ternary.TraceFaceSingle

/-! A single all-pair indicator on a ternary line. -/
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
open Classical in
noncomputable def cell (p x : Pt n) : Bool := if Hit p x then true else false

theorem present {p : Pt n} (h : Hit p x) : cell p x=true := by
  rw [cell,ite_eq_left h]

theorem vacant {p : Pt n} (h : ¬Hit p x) : cell p x=false := by
  rw [cell,ite_eq_right h]

theorem atLetter {p : Pt n} (v : ∀ i, i≠t → x i≠p i) (a : Fin 3) :
    cell p (TraceLine.set x t a)=decide (a≠p t) := by
  by_cases h : a=p t
  · have e : ¬Hit p (TraceLine.set x t a) := by
      intro s
      exact s t ((here x t a).trans h)
    rw [vacant e,h]
    simp
  have z : Hit p (TraceLine.set x t a) := by
    intro i
    by_cases e : i=t
    · subst i; rw [here]; exact h
    rw [there e]; exact v i e
  simp [present z,h]

end Ternary.TraceSplit
