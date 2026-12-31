import Ternary.IbisRegionReadings

/-! Simultaneous free and determining measurements without a dimension library. -/
namespace Ternary.IbisRegion
open Cycle Lift
set_option maxHeartbeats 10750000
set_option maxRecDepth 10756

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
def points (X : Set n) := (TraceShell.cube n).filter X

theorem mem : x∈points X ↔ X x=true := by
  simp [points,TraceRing.full]

theorem existsBasis (X : Set n) : ∃ A, Basis X A := by
  obtain ⟨A,f,u,t⟩ := TraceLone.prune Even (points X)
  exact ⟨A,fun _ m => mem.mp (u _ m),f,fun F p q x b => t F p q x (mem.mpr b)⟩

theorem same (p : Basis X A) (q : Basis X B) : A.length=B.length :=
  Nat.le_antisymm (compare p.1 p.2.1 q.2.2) (compare q.1 q.2.1 p.2.2)

noncomputable def rank (X : Set n) := (Classical.choose (existsBasis X)).length

theorem size (p : Basis X A) : A.length=rank X :=
  same p (Classical.choose_spec (existsBasis X))

end Ternary.IbisRegion
