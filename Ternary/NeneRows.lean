import Ternary.FruitcrowEquality

/-! A one-tag realization with two full-prefix stars. -/
namespace Ternary.Nene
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
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
/-- One tag, one trigger, three suffix positions. -/
def families : List (List (Box 5)) :=
  [[(.one 1,.omitOne 0,.one 0,.one 0,.one 0,()),
    (.one 1,.omitOne 1,.one 0,.one 0,.one 0,()),
    (.one 1,.omitOne 2,.one 0,.one 0,.one 0,())],
   [(.one 2,.omitOne 0,.one 1,.one 1,.one 1,()),
    (.one 2,.omitOne 1,.one 1,.one 1,.one 1,()),
    (.one 2,.omitOne 2,.one 1,.one 1,.one 1,())],
   [(.one 0,.omitOne 0,.one 2,.one 2,.one 2,()),
    (.one 0,.omitOne 1,.one 2,.one 2,.one 2,()),
    (.one 0,.omitOne 2,.one 2,.one 2,.one 2,())],
   [(.one 0,.omitOne 0,.one 0,.omitOne 2,.omitOne 0,()),
    (.one 0,.omitOne 1,.one 0,.omitOne 1,.omitOne 2,()),
    (.one 0,.omitOne 2,.one 0,.omitOne 1,.omitOne 0,()),
    (.one 0,.omitOne 0,.one 0,.omitOne 0,.omitOne 2,()),
    (.one 0,.omitOne 2,.one 0,.omitOne 0,.omitOne 1,()),
    (.one 0,.omitOne 1,.one 0,.omitOne 2,.omitOne 1,())],
   [(.one 1,.omitOne 0,.omitOne 2,.one 1,.omitOne 0,()),
    (.one 1,.omitOne 1,.omitOne 1,.one 1,.omitOne 2,()),
    (.one 1,.omitOne 2,.omitOne 1,.one 1,.omitOne 0,()),
    (.one 1,.omitOne 0,.omitOne 0,.one 1,.omitOne 2,()),
    (.one 1,.omitOne 2,.omitOne 0,.one 1,.omitOne 1,()),
    (.one 1,.omitOne 1,.omitOne 2,.one 1,.omitOne 1,())],
   [(.one 2,.omitOne 0,.omitOne 2,.omitOne 0,.one 2,()),
    (.one 2,.omitOne 1,.omitOne 1,.omitOne 2,.one 2,()),
    (.one 2,.omitOne 2,.omitOne 1,.omitOne 0,.one 2,()),
    (.one 2,.omitOne 0,.omitOne 0,.omitOne 2,.one 2,()),
    (.one 2,.omitOne 2,.omitOne 0,.omitOne 1,.one 2,()),
    (.one 2,.omitOne 1,.omitOne 2,.omitOne 1,.one 2,())],
   [(.one 0,.omitOne 0,.omitOne 0,.omitOne 1,.omitOne 2,()),
    (.one 0,.omitOne 1,.omitOne 0,.omitOne 1,.omitOne 2,()),
    (.one 0,.omitOne 2,.omitOne 0,.omitOne 1,.omitOne 2,())]]

def ordinary := families.flatten

theorem counts : families.map List.length=[3,3,3,6,6,6,3] ∧ ordinary.length=30 :=
  by decide +kernel

theorem physical_groups : Solid families := by
  have q : families.all Drongo.hasDoubles=true := by decide +kernel
  exact fun C m => even (Drongo.verified (List.all_eq_true.mp q C m))

end Ternary.Nene
