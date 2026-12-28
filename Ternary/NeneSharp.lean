import Ternary.NenePrice

/-! Equality in the two-star pooling bound, with the triple windows identified. -/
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

theorem two_windows : number (none,none,none,())=3 ∧
    number (some 0,some 1,some 2,())=3 := by decide +kernel

theorem no_extra_masks : crop none (crop none filler)=[] := dominoes.2

theorem sharp : Mixed ordinary filler ∧ (∀ C∈families, Panel C) ∧
    Solid families ∧ Drongo.WholeCube seed ∧
    save (together families rowBit)=Railbird.base families rowBit+spill families rowBit ∧
    spill families rowBit=1 := by
  have h : Drongo.WholeCube seed := by
    refine ⟨?_,low_joint⟩
    intro C m
    obtain ⟨P,u,rfl⟩ := List.mem_map.mp m
    exact valid P u
  exact ⟨mixed,panels,physical_groups,h,
    by rw [obstruction.1,obstruction.2.1,obstruction.2.2],obstruction.2.2⟩

end Ternary.Nene
