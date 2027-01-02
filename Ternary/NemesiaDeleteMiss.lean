import Ternary.NemesiaDeleteNeeded

/-! No trit can be accepted by the entire proper list. -/
namespace Ternary.NemesiaDelete
open Cycle Lift
set_option maxHeartbeats 20490000
set_option maxRecDepth 20496

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue

theorem no_at (hk : 0<k) (h : Grid k (q::Q) Y) (u : Proper (q::Q) Y) (t : Fin 3) :
    ∃ z ∈ Y, q t z=false := by
  apply Classical.byContradiction
  intro v
  have w : Y.filter (q t)=Y := List.filter_eq_self.mpr (by
    intro a ha
    cases e : q t a
    · exact False.elim (v ⟨a,ha,e⟩)
    · rfl)
  have h0 := section_at h t
  rw [w] at h0
  have a0 := tail_alive (live u) (q t)
  rw [w] at a0
  obtain ⟨a,ha,_⟩ := yes_at hk h t
  have e (i : Fin 3) : q i a=true :=
    List.filter_eq_self.mp (exhaust List.filter_sublist h0 (section_at h i) a0) a ha
  have g := u a ha q List.mem_cons_self
  simp [arity,e] at g

end Ternary.NemesiaDelete
