import Ternary.PipetteTwin

/-! Every profile is saturated at strict distance less than the dimension. -/
namespace Ternary.Pipette
open Cycle Lift
set_option maxHeartbeats 6770000
set_option maxRecDepth 6776

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing Blossomwing Dodo
open Stonebird Goldwing Waterdove Chinwing Plumelet Skyrunner Antwing
variable {d : Nat} {L : List Tile} {b : Tile} {x y : Pt}


theorem rims (v : Close d L) :
    value d L (d-1) 1 0 = 2 ∧ value d L 1 (d-1) 0 = 2 ∧
    value d L 1 0 (d-1) = 2 := by
  have t := v.dim
  obtain ⟨u,w,m⟩ := pairs_equal v
  exact ⟨together v (by omega) (by omega) (.inl rfl) (.inl rfl) (by omega) u,
    together v (by omega) (by omega) (.inr (.inl rfl)) (.inr (.inl rfl)) (by omega) w,
    together v (by omega) (by omega) (.inr (.inr rfl)) (.inr (.inr rfl)) (by omega) m⟩

theorem ends (v : Close d L) :
    value d L d 0 0=2 ∧ value d L 0 d 0=2 ∧ value d L 0 0 d=2 := by
  have t := v.dim
  have at_point (a : Hue) : score d L (List.replicate d a) = 2 :=
    saturated (by omega) v.cover v.sym (by simp)
      (fun _ k p => mono (by omega) p (shape (by omega) v.cover v.sym k))
  have u := at_point 0
  have y := at_point 1
  have z := at_point 2
  simp [score,tri,replicate_count] at u y z
  exact ⟨u,y,z⟩

theorem every (v : Close d L) {i j k : Nat} (e : i+j+k=d) :
    value d L i j k = 2 := by
  have t := v.dim
  obtain ⟨r,s,m⟩ := ends v
  obtain ⟨u,w,z⟩ := rims v
  obtain ⟨p,q,g⟩ := pairs_equal v
  have a : value d L (d-1) 0 1 = 2 := p.symm.trans u
  have b : value d L 0 (d-1) 1 = 2 := q.symm.trans w
  have c : value d L 0 1 (d-1) = 2 := g.symm.trans z
  by_cases h : i=d
  · rw [h,show j=0 by omega,show k=0 by omega,r]
  by_cases h' : j=d
  · rw [h',show i=0 by omega,show k=0 by omega,s]
  by_cases h'' : k=d
  · rw [h'',show i=0 by omega,show j=0 by omega,m]
  by_cases l : i=d-1
  · by_cases f : j=0
    · rw [l,f,show k=1 by omega,a]
    rw [l,show j=1 by omega,show k=0 by omega,u]
  by_cases l' : j=d-1
  · by_cases f : i=0
    · rw [l',f,show k=1 by omega,b]
    rw [l',show i=1 by omega,show k=0 by omega,w]
  by_cases l'' : k=d-1
  · by_cases f : i=0
    · rw [l'',f,show j=1 by omega,c]
    rw [l'',show i=1 by omega,show j=0 by omega,z]
  exact middle v e (by omega) (by omega) (by omega)

end Ternary.Pipette
