import Ternary.DrongoCheck

/-! Seven disjointly tagged partial doubles on six coordinates. -/
namespace Ternary.Drongo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow

/-- Three triangles, three six-cycles and one affine nine. -/
def families : List (List (Box 6)) :=
  [[(.one 0,.one 0,.omitOne 0,.one 0,.one 0,.one 0,()),
    (.one 0,.one 0,.omitOne 1,.one 0,.one 0,.one 0,()),
    (.one 0,.one 0,.omitOne 2,.one 0,.one 0,.one 0,())],
   [(.one 1,.one 0,.omitOne 0,.one 1,.one 1,.one 1,()),
    (.one 1,.one 0,.omitOne 1,.one 1,.one 1,.one 1,()),
    (.one 1,.one 0,.omitOne 2,.one 1,.one 1,.one 1,())],
   [(.one 2,.one 0,.omitOne 0,.one 2,.one 2,.one 2,()),
    (.one 2,.one 0,.omitOne 1,.one 2,.one 2,.one 2,()),
    (.one 2,.one 0,.omitOne 2,.one 2,.one 2,.one 2,())],
   [(.one 0,.one 1,.omitOne 0,.one 0,.omitOne 2,.omitOne 0,()),
    (.one 0,.one 1,.omitOne 1,.one 0,.omitOne 1,.omitOne 2,()),
    (.one 0,.one 1,.omitOne 2,.one 0,.omitOne 1,.omitOne 0,()),
    (.one 0,.one 1,.omitOne 0,.one 0,.omitOne 0,.omitOne 2,()),
    (.one 0,.one 1,.omitOne 2,.one 0,.omitOne 0,.omitOne 1,()),
    (.one 0,.one 1,.omitOne 1,.one 0,.omitOne 2,.omitOne 1,())],
   [(.one 1,.one 1,.omitOne 0,.omitOne 2,.one 0,.omitOne 0,()),
    (.one 1,.one 1,.omitOne 1,.omitOne 1,.one 0,.omitOne 2,()),
    (.one 1,.one 1,.omitOne 2,.omitOne 1,.one 0,.omitOne 0,()),
    (.one 1,.one 1,.omitOne 0,.omitOne 0,.one 0,.omitOne 2,()),
    (.one 1,.one 1,.omitOne 2,.omitOne 0,.one 0,.omitOne 1,()),
    (.one 1,.one 1,.omitOne 1,.omitOne 2,.one 0,.omitOne 1,())],
   [(.one 2,.one 1,.omitOne 0,.omitOne 2,.omitOne 0,.one 0,()),
    (.one 2,.one 1,.omitOne 1,.omitOne 1,.omitOne 2,.one 0,()),
    (.one 2,.one 1,.omitOne 2,.omitOne 1,.omitOne 0,.one 0,()),
    (.one 2,.one 1,.omitOne 0,.omitOne 0,.omitOne 2,.one 0,()),
    (.one 2,.one 1,.omitOne 2,.omitOne 0,.omitOne 1,.one 0,()),
    (.one 2,.one 1,.omitOne 1,.omitOne 2,.omitOne 1,.one 0,())],
   [(.one 0,.one 2,.omitOne 1,.omitOne 1,.omitOne 2,.omitOne 0,()),
    (.one 0,.one 2,.omitOne 0,.omitOne 0,.omitOne 2,.omitOne 1,()),
    (.one 0,.one 2,.omitOne 2,.omitOne 0,.omitOne 0,.omitOne 0,()),
    (.one 0,.one 2,.omitOne 1,.omitOne 2,.omitOne 0,.omitOne 1,()),
    (.one 0,.one 2,.omitOne 2,.omitOne 1,.omitOne 1,.omitOne 1,()),
    (.one 0,.one 2,.omitOne 0,.omitOne 2,.omitOne 1,.omitOne 0,()),
    (.one 0,.one 2,.omitOne 0,.omitOne 1,.omitOne 0,.omitOne 2,()),
    (.one 0,.one 2,.omitOne 2,.omitOne 2,.omitOne 2,.omitOne 2,()),
    (.one 0,.one 2,.omitOne 1,.omitOne 0,.omitOne 1,.omitOne 2,())]]

def ordinary := families.flatten

theorem counts : families.map List.length=[3,3,3,6,6,6,9] ∧ ordinary.length=36 :=
  by decide +kernel

theorem physical_groups : Solid families := by
  have q : families.all hasDoubles=true := by decide +kernel
  exact fun C m => even (verified (List.all_eq_true.mp q C m))

end Ternary.Drongo
