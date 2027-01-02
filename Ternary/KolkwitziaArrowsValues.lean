import Ternary.KolkwitziaArrowsList

/-! Recover an ordered pair of unequal values. -/
namespace Ternary.KolkwitziaArrows
open Cycle Lift
set_option maxHeartbeats 19290000
set_option maxRecDepth 19296

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount

theorem member {a b : α} {x : List α} (ha : a ∈ x) (hb : b ∈ x) (e : a≠b) :
    (a,b) ∈ arrows x := by
  induction x with
  | nil => contradiction
  | cons i x ih =>
    rw [arrows,List.mem_append,List.mem_append]
    rcases List.mem_cons.mp ha with rfl|hx
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨b,(List.mem_cons.mp hb).resolve_left
        (Ne.symm e),rfl⟩))
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨a,hx,rfl⟩))
    · exact Or.inr (ih hx hb)

end Ternary.KolkwitziaArrows
