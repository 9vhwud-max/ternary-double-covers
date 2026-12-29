import Ternary.PinkfootCensus

/-! A universal incidence inequality and a sufficient average degree of nine halves. -/
namespace Ternary.Pinkfoot
open Lower Chart
set_option maxHeartbeats 3790000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem local_price (h : Double L) (x : Window d) :
    5≤duos L (lit x)+2*count L x+2*ind (Thin L) x := by
  have := oddGraph h x
  have := windowCost h x
  have : count L x % 4 + 2 * carry L x = 2 := carry_formula h x
  unfold ind Thin
  split <;> omega

theorem graph_bound (h : Double L) : 15*2^d≤4*CometInd.edges L + 6*L.length := by
  have y := census_mono 1 1 (local_price h)
  simp only [census_const,census_add,census_mul,liveCount,census_count] at y
  have p := triples h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,Nat.mul_add,
    Nat.mul_left_comm (2^d) 4,Nat.mul_left_comm (2^d) 6]
  rw [show 1+3*1=2*2 by decide] at y
  omega

theorem sufficient (h : Double L) (e : 4*CometInd.edges L≤9*L.length) :
    2^d≤L.length := by
  have := graph_bound h
  omega

end Ternary.Pinkfoot
