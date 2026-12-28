import Ternary.OilbirdThree

/-! Use a single contested free label among the outstanding sheets. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


variable {p s : Bool} {e f g : Sheet (j+1)}

/-- Allow the third label to be arbitrary when both leading slots are fixed. -/
theorem branch
    (a : p=true → e.1=none → f.1=none → False)
    (b : p=true → s=true → e.1=none → False)
    (c : p=true → s=true → f.1=none → False)
    (h : ∀ u, Bound (triple (flipAt u e.1 p) e.2 (flipAt u f.1 p) f.2
                          (flipAt u g.1 s) g.2)) :
    Bound (triple p e p f s g) := by
  let Y := fun u => triple (flipAt u e.1 p) e.2 (flipAt u f.1 p) f.2
    (flipAt u g.1 s) g.2
  refine step (X:=triple p e p f s g) (Y:=Y) ?_ ?_ h
  · rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) u
    all_goals simp [Y,triple]
  intro v hv w hw he hf
  unfold triple at hv hw
  grind

end Ternary.Oilbird
