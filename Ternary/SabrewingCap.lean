import Ternary.ScrubwrenCap

/-! Charge each edge only on scarce windows, capped by its visibility. -/
namespace Ternary.Sabrewing
open Lower Chart
set_option maxHeartbeats 3820000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut Scrubwren
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p : Box d → Box d → Nat} {k : Nat}

noncomputable def fee (p : Box d → Box d → Nat) (L : List (Box d)) (x : Window d) :=
  duos L fun b c => p b c * toll L x b c

noncomputable def budgetCap (p : Box d → Box d → Nat) (L : List (Box d)) :=
  duos L fun b c => p b c * cap b c (2^d*adj b c)

theorem covered (h : Double L) (p : Box d → Box d → Nat) :
    2*census 1 1 (fee p L)≤budgetCap p L := by
  unfold fee budgetCap
  rw [allPairs (fun x b c => p b c*toll L x b c),← scale]
  apply Pinkfoot.duo_le
  intro b u c v
  rw [census_mul,Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (half_toll h u v)

theorem modest (p : Box d → Box d → Nat) (L : List (Box d)) :
    budgetCap p L ≤ 2^d * budget p L ∧ budgetCap p L ≤ 2*rate p L := by
  unfold budgetCap budget rate
  constructor
  · rw [← scale]
    apply Pinkfoot.duo_le
    intro b _ c _
    rw [Nat.mul_left_comm (2^d)]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left ..)
  rw [← scale]
  apply Pinkfoot.duo_le
  intro b _ c _
  rw [Nat.mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.min_le_right ..)

end Ternary.Sabrewing
