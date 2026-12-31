import Ternary.TraceCodeLower

/-! Even fields are determined by their binary entries. -/
namespace Ternary.TraceCode
open Cycle Lift
set_option maxHeartbeats 10400000
set_option maxRecDepth 10406

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
open TraceRing (Binary inside)
theorem gridTotal (n : Nat) : Total Even (grid n) := by
  intro f p q
  suffices ∀ m, ∀ x, weight x=m → f x=false from fun x => this _ x rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x e
    by_cases v : ∃ t, x t=2
    · obtain ⟨t,b⟩ := v
      subst m
      rw [split p b,ih _ (lower b (by decide : (0 : Fin 3)≠2)) _ rfl,
        ih _ (lower b (by decide : (1 : Fin 3)≠2)) _ rfl]
      rfl
    exact q x (inside.mpr fun i h => v ⟨i,h⟩)

theorem linear (n : Nat) : Linear (Even (n:=n)) :=
  fun p q => TraceSplit.combine p q

end Ternary.TraceCode
