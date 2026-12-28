import Ternary.RailbirdCylinder

/-! An exact three-coordinate example for the joint recursion. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

/-- Two disjoint suffix signals with a genuine carried half-unit each. -/
def strip (a : Bool) : Signal 3 := fun w =>
  match w.1, w.2.1 with
  | some u, some v =>
    if u=v then 0 else
      shows w.2.2.1 (if a then .one 0 else .omitOne 0)
  | _,_ => 0

def pairTest :=
  (save (strip true), save (strip false), hits [true,false] strip,
   spill [true,false] strip, save (together [true,false] strip))

theorem test : pairTest=(1,1,2,1,3) := by decide +kernel

end Ternary.Railbird
