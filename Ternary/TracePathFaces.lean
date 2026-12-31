import Ternary.TracePairSwitch

/-! Constancy over an entire shared face. -/
namespace Ternary.TracePath
open Cycle Lift
set_option maxHeartbeats 10190000
set_option maxRecDepth 10196

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
variable {w : ι → Pt n} {i j k l : ι}
open TraceBand (Thin Twice Inside)
theorem constant (d : Thin w) (p : Even F) (s : Inside w F) (u : i≠j)
    (b : Hit (w i) x) (c : Hit (w j) x)
    (h : Hit (w i) y) (r : Hit (w j) y) : F x=F y := by
  suffices ∀ m, ∀ x, TraceTurn.dist x y=m → Hit (w i) x → Hit (w j) x →
      F x=F y from this _ x rfl b c
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x e l f
    by_cases v : x=y
    · rw [v]
    obtain ⟨t,k⟩ := TraceMeet.different v
    subst m
    rw [TracePair.edge d p s u l f k (h t) (r t)]
    exact ih _ (TraceTurn.toward k) _ rfl (TraceLine.turn l (h t))
      (TraceLine.turn f (r t))

end Ternary.TracePath
