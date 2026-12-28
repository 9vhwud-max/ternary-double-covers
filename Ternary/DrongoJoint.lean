import Ternary.DrongoTrigger

/-! The seven distinct residual signals jointly force saving eight. -/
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

theorem joint : together families rowBit=fun _ => 1 := by
  funext w
  have u := mixed_charge mixed (cloud w)
  rw [no_masks] at u
  change total families (fun C => bit C (cloud w))%2=1
  rw [←flatten_high physical_groups]
  unfold ordinary bit at u
  unfold bit
  omega

theorem obstruction : save (together families rowBit)=8 ∧
    Railbird.base families rowBit=7 ∧ spill families rowBit=2 := by
  refine ⟨?_,private_price,?_⟩
  · rw [joint,uniform]
  decide +kernel

def number (w : Window 3) := total families (fun C => rowBit C w)

theorem spectrum : census 1 1 (d:=3) (fun w => if number w=1 then 1 else 0)=57 ∧
    census 1 1 (d:=3) (fun w => if number w=3 then 1 else 0)=7 := by
  decide +kernel

end Ternary.Drongo
