import Ternary.RosefinchEscape

/-! The nine-entry boundary really has zero diagonal. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

def affineNine : List (Box 4) := Elm.vertex :: Elm.petals

theorem nine_cost : CometCore.weight affineNine=144 := by decide +kernel

theorem zero_diagonal : coeff Elm.vertex (bit affineNine)=0 := by
  have p : Twice affineNine := Elm.affine
  have g : Panel affineNine := (nine_ready (even p) (by decide)).2 (by rw [nine_cost];decide)
  have q := diagonal g (panel_align g (show Elm.vertex∈affineNine from List.mem_cons_self)
    (b:=Elm.vertex) (fun _ => rfl)) p
  rw [nine_cost,show affineNine.length=9 by rfl] at q
  omega

theorem sample_entry : coeff (j:=4) (.one 0,.omitOne 1,.omitOne 1,.omitOne 1,())
    (bit affineNine)=36 := by decide +kernel

end Ternary.Rosefinch
