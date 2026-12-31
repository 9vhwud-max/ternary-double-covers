import Ternary.TraceCrossPoint

/-! Indexed families with no triple intersection and their double locus. -/
namespace Ternary.TraceBand
open Cycle Lift
set_option maxHeartbeats 10170000
set_option maxRecDepth 10176

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
def Thin (w : ι → Pt n) : Prop :=
  ∀ {x i j k}, i≠j → Hit (w i) x → Hit (w j) x → Hit (w k) x → k=i ∨ k=j

def Twice (w : ι → Pt n) (x : Pt n) :=
  ∃ i j, i≠j ∧ Hit (w i) x ∧ Hit (w j) x

def Inside (w : ι → Pt n) (F : Pt n → Bool) : Prop :=
  ∀ x, F x=true → Twice w x

theorem another (p : Inside w F) (_s : Hit (w i) x) (a : F x=true) :
    ∃ j, i≠j ∧ Hit (w j) x := by
  obtain ⟨j,k,h,u,v⟩ := p x a
  by_cases r : i=j
  · subst j; exact ⟨k,h,v⟩
  exact ⟨j,r,u⟩

theorem locked (p : Thin w) (u : i≠j) (a : Hit (w i) x) (b : Hit (w j) x)
    (c : Hit (w k) x) (m : k≠i) : k=j := by
  rcases p u a b c with z|z
  · exact False.elim (m z)
  exact z

end Ternary.TraceBand
