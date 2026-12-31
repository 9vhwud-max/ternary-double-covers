import Ternary.IbisAugmentGreedy

/-! Extend a basis without moving its positions. -/
namespace Ternary.IbisAugment
open Cycle Lift
set_option maxHeartbeats 10780000
set_option maxRecDepth 10786

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
theorem extend (p : Basis X C) (Y : Set n) :
    ∃ A, Within Y A ∧ Basis (cup X Y) (A++C) := by
  obtain ⟨A,a,f,m⟩ := add p.2.1 (IbisRegion.points Y)
  refine ⟨A,fun _ t => IbisRegion.mem.mp (a _ t),?_,f,?_⟩
  · intro x t
    apply IbisOrder.test.mpr
    rcases List.mem_append.mp t with y|y
    · exact Or.inr (IbisRegion.mem.mp (a x y))
    exact Or.inl (p.1 x y)
  intro F b z x t
  rcases IbisOrder.test.mp t with e|e
  · exact p.2.2 F b (fun _ r => z _ (List.mem_append.mpr (Or.inr r))) x e
  exact m F b z x (IbisRegion.mem.mpr e)

theorem diff (p : Basis X C) (Y : Set n) :
    ∃ A, Within Y A ∧ Reads (cup X Y) (A++C) ∧ A.length+C.length=rank (cup X Y) := by
  obtain ⟨A,a,v⟩ := extend p Y
  exact ⟨A,a,v.2.2,by simpa only [List.length_append] using IbisRegion.size v⟩

end Ternary.IbisAugment
