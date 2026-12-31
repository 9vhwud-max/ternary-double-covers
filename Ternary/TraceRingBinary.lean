import Ternary.TraceShellDistinct

/-! Which points occur on the binary grid. -/
namespace Ternary.TraceRing
open Cycle Lift
set_option maxHeartbeats 10380000
set_option maxRecDepth 10386

open TraceLine (Pt Hit Even here there)
open TraceList (Null Total Free Linear)
variable {n : Nat} {x y : Pt n} {a b : Fin 3} {t : Fin n}
variable {B D : List (Pt n)} {F : Pt n → Bool}
open TraceShell (grow grid cube)
def Binary (x : Pt n) := ∀ i, x i≠2

theorem base (x : Pt 0) : x=(fun i => Fin.elim0 i) := by
  funext i; exact Fin.elim0 i

theorem part (b : Binary x) (k : a≠2) : Binary (grow a x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact k
  | succ i => simpa using b i

theorem inside : x∈grid n ↔ Binary x := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => List.mem_singleton.mpr (base x)⟩
  | succ n ih =>
    rw [grid,List.mem_append]
    constructor
    · rintro (h|h) <;> obtain ⟨y,q,rfl⟩ := List.mem_map.mp h <;>
        exact part (ih.mp q) (by decide)
    intro b
    have h : (fun i : Fin n => x i.succ)∈grid n := ih.mpr (fun i => b i.succ)
    have v := TraceShell.parts x
    rcases (show ∀ a : Fin 3, a≠2 → a=0 ∨ a=1 by decide) _ (b 0) with e|e <;>
      rw [e] at v
    · exact Or.inl (List.mem_map.mpr ⟨_,h,v⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,h,v⟩)

end Ternary.TraceRing
