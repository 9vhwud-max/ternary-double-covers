import Ternary.RavenTotal

/-! The incompatible bounds sixty and fifty-three. -/
namespace Ternary.Raven
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}

variable {G : List (List (Box 5))} {B : List (Box 5)}

theorem fewer (h : Mixed G.flatten B) (e : Solid G) (p : ∀ C∈G, Panel C)
    (z : G.flatten.length+B.length<32+groups G) :
    total G arcs≤53 := by
  have := global_bound h e p
  omega

theorem sixty (h : Mixed G.flatten B) (e : Solid G) (p : ∀ C∈G, Panel C)
    (z : G.flatten.length+B.length<32+groups G) :
    60≤total G arcs :=
  requirement (all_pairs h e p z)

theorem five_panels (h : Mixed G.flatten B) (e : Solid G) (p : ∀ C∈G, Panel C) :
    32+groups G≤G.flatten.length+B.length := by
  apply Nat.le_of_not_gt;intro z
  have := sixty h e p z
  have := fewer h e p z
  omega

end Ternary.Raven
