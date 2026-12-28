import Ternary.OilbirdTwins

/-! Two labels in the same state guide each cut. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


/-- If a label is still cold, two labels in the same state can
be put first by a cyclic rotation. -/
def Game (j : Nat) := ∀ (e f g : Sheet j) (p s : Bool),
    (p=true → s=true → False) → Bound (triple p e p f s g)

theorem shuffle (h : Game j) (e f g : Sheet j) (p q s : Bool)
    (w : p=true → q=true → s=true → False) :
    Bound (triple p e q f s g) := by
  by_cases a : p=q
  · subst q;exact h e f g p s (fun x y => w x x y)
  by_cases b : q=s
  · subst s
    exact rotate (h f g e q p (fun x y => w y x x))
  have c : s=p := by cases p <;> cases q <;> cases s <;> grind
  subst s
  exact rotate (rotate (h g e f p q (fun x y => w x y x)))

theorem separate_turn {e f g : Sheet (j+1)} {p s : Bool}
    (z : p=true → s=true → False) (v : Different e f) (h : Game j) :
    Bound (triple p e p f s g) := by
  refine branch (fun _ x y => v (by simp [x,y])) (fun a b _ => z a b)
    (fun a b _ => z a b) (fun u => shuffle h _ _ _ _ _ _ ?_)
  intro a b c
  cases u with
  | some t => exact z (by simpa [flipAt] using a) (by simpa [flipAt] using c)
  | none =>
    apply v
    cases p <;> simp [flipAt] at a b <;> simp [a,b]

theorem game (j) : Game j := by
  induction j with
  | zero =>
    intro e f g p s w
    exact three_ready trivial trivial trivial
  | succ j ih =>
    intro e f g p s w
    by_cases b : Parallel e f
    · exact twins _ _ _ _ _ b
    obtain ⟨r,h,gap⟩ := expose e f b
    exact triple_move h (separate_turn w gap ih)

end Ternary.Oilbird
