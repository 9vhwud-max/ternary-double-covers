import Ternary.RiverlarkNormal

/-! Realization at the level of match tables. -/
namespace Ternary.Riverlark
open Cycle Lift
set_option maxHeartbeats 6850000
set_option maxRecDepth 6856

open Rustywing Amberwing Sandwing Windhover Moonlark Icewing
variable {d k : Nat} {x y : Pt} {g : Table}


theorem match_iff {a i j : Hue} (p : paintSide a i = paintSide a j) :
    (i=a ↔ j=a) := by
  revert a i j
  decide

theorem follows (B : Hue → Nat) (ws : Weights) :
    Tracks ws.length (formula B ws) := by
  induction ws with
  | nil =>
    intro a x y _ _ _
    rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    intro a x y m n e
    cases x with
    | nil => cases m
    | cons i x =>
      cases y with
      | nil => cases n
      | cons j y =>
        change paintSide a i::paint a x=paintSide a j::paint a y at e
        obtain ⟨k,l⟩ := List.cons.inj e
        rw [formula,formula,ih a x y (Nat.succ.inj m) (Nat.succ.inj n) l]
        simp only [match_iff k]

theorem valid (B : Hue → Nat) (ws : Weights) :
    Layer ws.length (weight B ws) (formula B ws) := by
  induction ws with
  | nil =>
    refine ⟨follows _ _,?_⟩
    intro x _
    rfl
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    rw [weight_cons]
    exact Icewing.join (follows B ((u,v)::ws)) ih (extension B u v ws)

end Ternary.Riverlark
