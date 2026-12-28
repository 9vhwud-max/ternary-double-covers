import Ternary.CurassowTight

/-! An odd child sum in a panel low bit uses three nonzero children. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

theorem child_small (h : Panel L) (u) : save (cut (firstBit L) u)≤1 := by
  rw [low_child]
  exact low_price (panel_sub h (crop_row _ u))

theorem child_digit (L : List (Box (d+1))) (u w) :
    cut (firstBit L) u w ≤ save (cut (firstBit L) u) := by
  rw [low_child];exact presence _ _

theorem three (h : Panel L) (q : pulse (firstBit L)=1) :
    Greylag.four (fun u => save (cut (firstBit L) u))=3 := by
  have e : save (firstBit L)≤1 := low_price h
  rw [split_save,q]
  by_cases x : save (firstBit L)=0
  · have r (u) : cut (firstBit L) u=(fun _ => 0) := by
      funext w
      have y := presence L (u,w)
      exact Nat.eq_zero_of_le_zero (by rw [x] at y;exact y)
    unfold pulse at q
    simp only [Greylag.four,r,blank] at q
    contradiction
  omega

theorem now_open (h : Panel L) (q : pulse (firstBit L)=1) : OpenAxis (firstBit L) 0 := by
  apply Classical.byContradiction;intro e
  obtain ⟨s,k⟩ := closed_axis e
  have r (u : Cut) : save (cut (firstBit L) u)≤shows u s := by
    rcases admits_bit u (some s) with y|y
    · have a : cut (firstBit L) u=(fun _ => 0) := by
        funext w
        have z : firstBit L (u,w)≠1 := fun m => (by
          have t : shows u s=1 := k (u,w) m
          change shows u s=0 at y;omega)
        have := digit L (u,w)
        change firstBit L (u,w)=0
        omega
      rw [a,blank];exact Nat.zero_le _
    exact Nat.le_trans (child_small h u) (Nat.le_of_eq y.symm)
  have t := four_mono r
  rw [faces,three h q] at t
  omega

end Ternary.Curassow
