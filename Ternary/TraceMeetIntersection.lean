import Ternary.TraceMeetLetters

/-! Any two nonempty line-even sets of ternary points intersect. -/
namespace Ternary.TraceMeet
open Cycle Lift
set_option maxHeartbeats 10150000
set_option maxRecDepth 10156

open TraceLine (Pt Hit Apart Even here there stay)
variable {ι : Type} {n : Nat} {x y : Pt n} {t : Fin n} {a b c : Fin 3}
variable {F G : Pt n → Bool}
theorem different (v : x≠y) : ∃ t, x t≠y t := by
  exact Classical.byContradiction fun u =>
    v (funext fun i => Classical.byContradiction fun j => u ⟨i,j⟩)

theorem intersect (p : Even F) (q : Even G) (l : F x=true) (r : G y=true) :
    ∃ z, F z=true ∧ G z=true := by
  suffices ∀ m, ∀ x y, TraceTurn.dist x y=m → F x=true → G y=true →
      ∃ z, F z=true ∧ G z=true from this _ x y rfl l r
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x y e u v
    by_cases w : x=y
    · subst y; exact ⟨x,u,v⟩
    obtain ⟨t,j⟩ := different w
    obtain ⟨a,f,g⟩ := agree p q u v t
    subst m
    exact ih _ (TraceTurn.closer j a) _ _ rfl f g

end Ternary.TraceMeet
