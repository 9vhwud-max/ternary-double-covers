import Ternary.FlowerpiercerGlobal

/-! Average degree at most five suffices, with nonnegative local refunds retained. -/
namespace Ternary.Flowerpiercer
open Lower Chart
set_option maxHeartbeats 4150000
set_option maxRecDepth 4156

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem average (h : Double L) :
    9*2^d≤2*CometInd.edges L+4*L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,← Nat.mul_pow,show 2*2=4 by decide]
  have := global_bound h
  omega

theorem five (h : Double L) (t : 2*CometInd.edges L≤5*L.length) :
    2^d≤L.length := by
  have := average h
  omega

theorem necessary (h : Double L) (t : L.length<2^d) :
    5*L.length+9≤2*CometInd.edges L := by
  have := average h
  omega

theorem heavy (h : Double L) (t : 2^d*(2*CometInd.edges L) ≤
    2^d*(5*L.length)+DawnCut.excess L+4*DawnCut.pairsSaved L+census 1 1 (surplus L)) :
    2^d≤L.length := by
  have w := global_bound h
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 4] at w
  rw [Nat.mul_left_comm (2^d) 5] at t
  omega

end Ternary.Flowerpiercer
