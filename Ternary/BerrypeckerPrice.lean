import Ternary.BerrypeckerSpares

/-! A uniform price retaining the five-window and imbalance refunds. -/
namespace Ternary.Berrypecker
open Lower Chart
set_option maxHeartbeats 3950000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem local_bound (h : Double L) (x : Window d) :
    21+2*ind (Five L) x+2*Gyrfalcon.cost L x+
      3*DawnCut.boundary L x+12*DawnCut.refund L x ≤
        5*duos L (lit x)+9*count L x+6*ind (Thin L) x := by
  have := DawnCut.localMarks h x
  have := DawnCut.localEdges h x
  have := DawnCut.single L x
  have := DawnCut.evenBoundary L x
  have := oddGraph h x
  have := any L x
  have v3 : Thin L x → Gyrfalcon.cost L x=0 := at_three
  have v5 : Five L x → Gyrfalcon.cost L x≤1 := at_five (Sandgrouse.partial_of_full h)
  unfold ind
  unfold Treetop.Five at v5 ⊢
  unfold Thin at v3 ⊢
  split <;> split <;> omega

theorem global_bound (h : Double L) :
    21*4^d+2*census 1 1 (ind (Five L))+3*DawnCut.excess L+12*DawnCut.pairsSaved L ≤
      2^d*(5*CometInd.edges L+9*L.length) := by
  have w := census_mono 1 1 (local_bound h)
  simp only [census_const,census_add,census_mul,liveCount,census_count] at w
  rw [show 1+3*1=4 by decide] at w
  have := Gyrfalcon.transfer (Sandgrouse.partial_of_full h)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 5,Nat.mul_left_comm (2^d) 9]
  unfold DawnCut.excess DawnCut.pairsSaved
  omega

end Ternary.Berrypecker
