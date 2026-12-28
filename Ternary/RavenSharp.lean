import Ternary.RavenCompute

/-! The six-box twist attains the all-rank interpolation. -/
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

def twist : List (Box 3) :=
  [(.omitOne 2,.omitOne 0,.omitOne 0,()),
   (.omitOne 1,.omitOne 1,.omitOne 2,()),
   (.omitOne 1,.omitOne 2,.omitOne 0,()),
   (.omitOne 0,.omitOne 0,.omitOne 2,()),
   (.omitOne 0,.omitOne 2,.omitOne 1,()),
   (.omitOne 2,.omitOne 1,.omitOne 1,())]

theorem example_data : score twist=6 ∧ volume twist=48 ∧ twist.length=6 :=
  by decide +kernel

theorem saturation : Panel twist ∧ Twice twist ∧ arcs twist=6 ∧
    34*arcs twist=3*volume twist+12*(twist.length-1) := by
  have u := example_data
  rw [←score_arcs]
  exact ⟨Drongo.certify (by decide +kernel),Drongo.verified (by decide +kernel),
    u.1,by omega⟩

end Ternary.Raven
