import Ternary.BlossomwingCorners

/-! Large rich profiles force equality. -/
namespace Ternary.Blossomwing
open Cycle Lift
set_option maxHeartbeats 6660000
set_option maxRecDepth 6666

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover Dryad Cloudwing
variable {d : Nat} {L : List Tile} {x : Pt}

def value (d : Nat) (L : List Tile) (i j k : Nat) :=
  freq d L 0 i + freq d L 1 j + freq d L 2 k

theorem by_profile {i j k : Nat} (p : Profile i j k x) :
    score d L x = value d L i j k := by
  simp only [score,value,tri,p.1,p.2.1,p.2.2]

theorem profile_le (v : LowCorners d L) {i j k : Nat} (e : i+j+k=d) :
    value d L i j k ≤ 2 := by
  let x : Pt := List.replicate i 0 ++ List.replicate j 1 ++ List.replicate k 2
  have p : Profile i j k x := by
    simp [x,Profile,List.count_append,replicate_count]
  have m : x.length=d := by simp [x]; omega
  have t := v.dim
  rw [←by_profile p]
  exact score_le (by omega) v.cover v.sym m

theorem rich_eq (v : LowCorners d L) {i j k : Nat} (e : i+j+k=d)
    (u : Rich i j k) {X : List Pt} (z : X.Nodup) (p : ∀ x∈X, Profile i j k x)
    (c : (L.map specialCost).sum < X.length) : value d L i j k = 2 := by
  have q := profile_le v e
  by_cases f : value d L i j k < 2
  · have w : ∀ x∈X, ∃ b∈L, Special b ∧ rank b ≤ 1 ∧ inc b x = 1 := by
      intro x g
      have m := p x g
      have y : x.length=d := by rw [←point_counts,m.1,m.2.1,m.2.2,e]
      have a : score d L x<2 := by rw [by_profile m]; exact f
      obtain ⟨b,l,r,n⟩ := shortage v.cover v.sym y a
      have j' := (shape v.dim v.cover v.sym l).resolve_left n
      have t : Rich (x.count 0) (x.count 1) (x.count 2) := by
        rw [m.1,m.2.1,m.2.2]
        exact u
      exact ⟨b,l,rich r j' t,j'.1,r⟩
    have y := at_most_once p z w
    omega
  omega

end Ternary.Blossomwing
