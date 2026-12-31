import Ternary.TagRemovalDescent

/-! Agreeing only at full coordinates. -/
namespace Ternary.TagCore
open Cycle Lift
set_option maxHeartbeats 7640000
set_option maxRecDepth 7646

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)

/-- Words are compared only where all three labels occur in the original list. -/
def Matches (L : List (Box d)) (f g : Colors d) :=
  ∀ i, Full L i → f i=g i

def cut (x : Colors (d+1)) (i : Fin (d+1)) : Colors d := fun j => x (old i j)

theorem restricts {L : List (Box (d+1))} {c : Box (d+1)} {w : Colors (d+1)}
    (h : Matches L (word c) w) (i : Fin (d+1)) (x : Hue) :
    Matches (restrictList L i x) (word (shrink c i)) (cut w i) := by
  intro j p
  exact (label c i j).trans (h _ (Suncrest.lift p))

theorem same {L : List (Box d)} (h : ∀ i, Full L i) {u v : Colors d}
    (t : Matches L u v) : u=v :=
  funext fun j => t _ (h j)

def CoreCap (L : List (Box d)) :=
  ∀ i, Full L i → ∀ a, ∃ u v : Colors d, ∀ c∈L, word c i=a →
    Matches L (word c) u ∨ Matches L (word c) v

end Ternary.TagCore
