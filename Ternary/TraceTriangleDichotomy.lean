import Ternary.TraceBreakErrors

/-! Two line-even proposals cannot both fail if their error sets are disjoint. -/
namespace Ternary.TraceTriangle
open Cycle Lift
set_option maxHeartbeats 10300000
set_option maxRecDepth 10306

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
open TracePath (link)
variable {r : ι} {u v : ι → Bool} {L : List ι}
open TraceFace (color Solo Sealed)
open TraceSplit (cell)
open TraceDefect (value All)
open TraceBreak (opposite)
theorem differs {H : Pt n → Bool} (v : H≠F) : ∃ x, (H x ^^ F x)=true := by
  apply Classical.byContradiction
  intro r
  apply v
  funext x
  exact (show ∀ a b : Bool, ¬(a ^^ b)=true → a=b by decide) _ _ (fun h => r ⟨x,h⟩)

theorem choose {H : Pt n → Bool} (p : Even F) (q : Even G) (r : Even H)
    (t : ∀ x, ¬((G x ^^ F x)=true ∧ (H x ^^ F x)=true)) :
    G=F ∨ H=F := by
  by_cases u : G=F
  · exact Or.inl u
  right
  apply Classical.byContradiction
  intro v
  obtain ⟨x,b⟩ := differs u
  obtain ⟨y,c⟩ := differs v
  obtain ⟨z,l,m⟩ := TraceMeet.intersect (TraceSplit.combine q p) (TraceSplit.combine r p)
    (x:=x) (y:=y) b c
  exact t z ⟨l,m⟩

end Ternary.TraceTriangle
