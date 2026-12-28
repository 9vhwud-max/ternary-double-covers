import Ternary.SandhillHigh

/-! At least one star costs seven; no splitting condition on unstarred words is needed. -/
namespace Ternary.Sandhill
open Lower Chart
set_option maxHeartbeats 2980000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Stonechat Antwren Rosella
variable {p : Trogon.Quad → Nat}

theorem seventh (h : Trogon.Rules p) : ∃ i, 7≤p [(i,none)] := by
  apply Classical.byContradiction
  intro hn
  have m (i : Fin 4) : p [(i,none)]≤6 := by
    have w : ¬7≤p [(i,none)] := fun t => hn ⟨i,t⟩
    omega
  have bad (A B C D : Fin 4) (v : [A,B,C,D].Nodup) :=
    Pittas.impossible (bounds h v m) (transport h v)
  by_cases z : Trogon.fill p none none none none=0
  · rcases Trogon.raise_all h none none none none (.inl rfl) z with w|w|w|w
    · refine bad 1 2 3 0 (by decide) (.inr fun i => ?_)
      exact Nat.le_trans (w.2 i) (Nat.le_of_eq (h.same (Trogon.fourth _ _ _ _)))
    · refine bad 0 2 3 1 (by decide) (.inr fun i => ?_)
      exact Nat.le_trans (w.2 i) (Nat.le_of_eq (h.same (.cons _ (Trogon.back _ _ _ _).symm)))
    · refine bad 0 1 3 2 (by decide) (.inr fun i => ?_)
      exact Nat.le_trans (w.2 i) (Nat.le_of_eq (h.same (.cons _ (.cons _ (.swap _ _ _)))))
    exact bad 0 1 2 3 (by decide) (.inr w.2)
  exact bad 0 1 2 3 (by decide) (.inl (Nat.pos_of_ne_zero z))

end Ternary.Sandhill
