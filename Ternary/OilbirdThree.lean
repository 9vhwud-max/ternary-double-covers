import Ternary.OilbirdCharge

/-! Three labelled templates and the static terminal case. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def triple (p : Bool) (e : Sheet j) (q : Bool) (f : Sheet j) (s : Bool)
    (g : Sheet j) : Palette j := fun a b =>
  (a=p ∧ b=e) ∨ (a=q ∧ b=f) ∨ (a=s ∧ b=g)

variable {e f g : Sheet j} {p q s : Bool}

theorem triple_move {r : Motion j} (c : Carries r)
    (a : Bound (triple p (r.tag e) q (r.tag f) s (r.tag g))) :
    Bound (triple p e q f s g) := by
  refine move (X:=triple p e q f s g) (Y:=triple p (r.tag e) q (r.tag f) s (r.tag g)) c ?_ a
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals simp [triple]

theorem rotate (h : Bound (triple q f s g p e)) :
    Bound (triple p e q f s g) := by
  apply weaker h
  intro a b
  unfold triple
  grind

theorem three_ready (a : Agree true e true f)
    (b : Agree true e true g) (c : Agree true f true g) :
    Bound (triple p e q f s g) := by
  refine start (X:=triple p e q f s g) ?_ ⟨p,e,.inl ⟨rfl,rfl⟩⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals first | exact agree_self _ _ _ | exact agree_early a | exact agree_early b |
    exact agree_early c | exact agree_early (agree_flip a) |
    exact agree_early (agree_flip b) | exact agree_early (agree_flip c)

end Ternary.Oilbird
