import Ternary.AlbatrossSweep

/-! Two pair patterns, five surviving triple assignments. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def wanted (p q : Ten) :=
  (identical p ⟨3,3,0,0,0,3,0,3,0,0⟩ &&
    identical q ⟨0,0,0,0,0,4,0,4,0,0⟩) ||
  (identical p ⟨4,2,0,0,0,2,0,4,0,0⟩ &&
    (identical q ⟨0,0,0,0,0,4,0,4,0,0⟩ ||
      identical q ⟨0,0,0,0,4,0,0,0,4,0⟩ ||
      identical q ⟨0,0,0,1,3,0,1,0,3,0⟩ ||
      identical q ⟨1,1,0,0,3,0,0,0,3,0⟩))

end Ternary.Albatross
