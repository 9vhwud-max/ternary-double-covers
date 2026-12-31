import Ternary.WindhoverScore

/-! Side counts and actual point counts. -/
namespace Ternary.Dryad
open Cycle Lift
set_option maxHeartbeats 6640000
set_option maxRecDepth 6646

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail Sandwing Windhover
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

theorem point_counts (x : Pt) : x.count 0 + x.count 1 + x.count 2 = x.length := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    rcases hues i with rfl|rfl|rfl <;> simp <;> omega

theorem dims (v : inc b x = 1) : b.length=x.length := by
  induction b generalizing x with
  | nil => cases x <;> first | rfl | cases v
  | cons s b ih =>
    cases x with
    | nil => cases v
    | cons j x =>
      rw [List.length_cons,List.length_cons,ih (split_inc v).2]

theorem bounds (v : inc b x = 1) (i : Hue) :
    ones b i ≤ x.count i ∧ x.count i + pairs b i ≤ x.length := by
  induction b generalizing x with
  | nil => cases x <;> simp [inc,ones,pairs] at *
  | cons s b ih =>
    cases x with
    | nil => cases v
    | cons j x =>
      obtain ⟨m,n⟩ := split_inc v
      obtain ⟨p,q⟩ := ih n
      unfold ones pairs at *
      cases s with
      | one a =>
        simp [Side.hit] at m
        subst a
        by_cases t : j=i <;> simp [t] <;> omega
      | omitOne a =>
        simp [Side.hit] at m
        by_cases t : j=i
        · subst i; simp [Ne.symm m]; omega
        by_cases y : a=i <;> simp [t,y] <;> omega

theorem tally_counts (v : inc b x = 1) :
    ones b 0 + ones b 1 + ones b 2 + rank b = x.count 0 + x.count 1 + x.count 2 := by
  rw [point_counts,←dims v]
  exact census b

end Ternary.Dryad
