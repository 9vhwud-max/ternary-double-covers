import Ternary.SabrewingCap

/-! The weighted triangle penalty with the simultaneous spectral cap. -/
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

theorem pointwise (h : Double L) (a : TrianglePrice L k p) (x : Window d) :
    5*k ≤ k*(5*duos L (bright x)+duos L (silent x)+2*boundary L x)+2*fee p L x := by
  by_cases r : Scarce L x
  · have z : fee p L x=discounted p L x := by simp [fee,discounted,toll,r]
    rw [z]
    exact debit h a x
  have t := remainder h x
  have u := evenBoundary L x
  have w := DawnCut.single L x
  have s : 5≤5*duos L (bright x)+duos L (silent x)+2*boundary L x := by
    unfold Scarce at r
    omega
  rw [Nat.mul_comm 5 k]
  exact Nat.le_trans (Nat.mul_le_mul_left k s) (Nat.le_add_right ..)

theorem weighted (h : Double L) (a : TrianglePrice L k p) :
    5*k*4^d + 4*k*pairsSaved L ≤
      k*(2^d*(CometInd.edges L+L.length)+2*isolated L) + budgetCap p L := by
  have r := census_mono 1 1 (pointwise h a)
  simp only [census_const,census_add,census_mul] at r
  change 5*k*4^d≤k*(5*isolated L+bulk L+2*excess L)+2*census 1 1 (fee p L) at r
  have t := covered h p
  rw [Nat.mul_add (2^d),edgesTotal h,marksTotal h]
  grind

end Ternary.Sabrewing
