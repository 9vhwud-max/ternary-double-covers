import Ternary.SkyrunnerCharge

/-! Saturation away from the corners and their nearest neighbours. -/
namespace Ternary.Skyrunner
open Cycle Lift
set_option maxHeartbeats 6750000
set_option maxRecDepth 6756

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}

theorem at_profile (v : Close d L) {i j k : Nat} (e : i+j+k=d) :
    value d L i j k ≤ 2 := by
  let x : Pt := List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  have p : Profile i j k x := by simp [x,Profile,List.count_append,replicate_count]
  have m : x.length=d := by simp [x]; omega
  have t := v.dim
  rw [←by_profile p]
  exact score_le (by omega) v.cover v.sym m

theorem middle (v : Close d L) {i j k : Nat} (e : i+j+k=d)
    (a : i+2≤d) (b : j+2≤d) (c : k+2≤d) : value d L i j k = 2 := by
  have t := v.dim
  have u := at_profile v e
  by_cases q : value d L i j k < 2
  · have z : (words d i j k).length ≤ (L.map irregular).sum := by
      apply inject (unique_words _ _ _ _)
      intro x g
      have p := histogram e x g
      obtain ⟨B,l,h,n,r⟩ := found v e p q
      exact ⟨B,l,n,h,fun y w k => thin_injective r.1 h k (same p (histogram e y w))⟩
    rw [total] at z
    have w := Plumelet.interior (by omega) e a b c
    have f := v.short
    omega
  omega

end Ternary.Skyrunner
