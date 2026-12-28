import Ternary.OilbirdBranch

/-! Spend common fixed slots until the equal patterns coincide. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem twins (e f g : Sheet j) (p s : Bool) (a : Parallel e f) :
    Bound (triple p e p f s g) := by
  induction j generalizing p s with
  | zero => exact three_ready trivial trivial trivial
  | succ j ih =>
    by_cases b : e=f
    · subst f
      obtain ⟨r,h,y⟩ := reorder e g
      exact triple_move h (three_ready (agree_self _ _ _) y y)
    obtain ⟨r,h,u,v,t⟩ := fix_front e f a b
    refine triple_move h (branch (fun _ x _ => u x) (fun _ _ => u) (fun _ _ => v) ?_)
    intro x
    simp only [flipAt,u,v,and_false,ite_false]
    exact ih _ _ _ _ _ t

end Ternary.Oilbird
