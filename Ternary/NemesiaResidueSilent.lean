import Ternary.NemesiaScopeAppend

/-! An unused state must fail every trit in at least one column. -/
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

theorem dead (h : Grid 0 Q Z) (hz : z ∈ Z) :
    ∃ q ∈ Q, arity q z=0 := by
  induction Q generalizing Z with
  | nil =>
    change Z.length=0 at h
    have e := List.length_pos_of_mem hz
    omega
  | cons q Q ih =>
    by_cases u : arity q z=0
    · exact ⟨q,List.mem_cons_self,u⟩
    obtain ⟨t,e⟩ := NemesiaColumn.find (Nat.pos_of_ne_zero u)
    obtain ⟨r,hr,w⟩ := ih (section_at h t) (List.mem_filter.mpr ⟨hz,e⟩)
    exact ⟨r,List.mem_cons_of_mem _ hr,w⟩

end Ternary.NemesiaResidue
