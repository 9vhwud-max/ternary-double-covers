import Ternary.NemesiaResidueSilent

/-! A fully live ambient grid contains no unused states. -/
namespace Ternary.NemesiaResidue
open Cycle Lift
set_option maxHeartbeats 20480000
set_option maxRecDepth 20486

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope

theorem missing (s : Y.Sublist X) (h : Grid k Q X) (e : Grid k Q Y)
    (ne : Y.length ≠ X.length) :
    ∃ q ∈ Q, ∃ z ∈ X, arity q z=0 := by
  obtain ⟨Z,v⟩ := s.exists_perm_append
  have a := v.length_eq
  rw [List.length_append] at a
  have b := subtract (perm_states v h) e
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil Z
    (show Z ≠ [] by intro g; simp [g] at a; omega)
  obtain ⟨q,hq,t⟩ := dead b hz
  exact ⟨q,hq,z,v.mem_iff.mpr (List.mem_append_right _ hz),t⟩

theorem exhaust (s : Y.Sublist X) (h : Grid k Q X) (e : Grid k Q Y)
    (v : Alive Q X) : Y=X := by
  apply s.eq_of_length
  apply Classical.byContradiction
  intro t
  obtain ⟨q,hq,z,hz,u⟩ := missing s h e t
  exact Nat.ne_of_gt (v z hz q hq) u

end Ternary.NemesiaResidue
