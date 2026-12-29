import Ternary.BerrypeckerPrice

/-! An unconditional sufficient average degree of twenty-four fifths. -/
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
theorem pentagon (h : Double L) :
    21*2^d≤5*CometInd.edges L+9*L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide]
  have := global_bound h
  omega

theorem sufficient (h : Double L) (u : 5*CometInd.edges L≤12*L.length) :
    2^d≤L.length := by
  have := pentagon h
  omega

theorem twentyone (h : Double L) (u : L.length<2^d) :
    12*L.length+21≤5*CometInd.edges L := by
  have := pentagon h
  omega

end Ternary.Berrypecker
