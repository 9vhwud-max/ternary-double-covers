import Ternary.BerrypeckerDegree

/-! Combine the new signed inequality and the mixed-edge entropy estimate. -/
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
theorem eliminate {k : Nat} (h : Double L) (a : Frogmouth.Limited L k) :
    (36+42*k)*4^d+4*k*census 1 1 (ind (Five L))+12*k*DawnCut.pairsSaved L ≤
      2^d*((24+18*k)*L.length+(3+10*k)*CometInd.edges L) := by
  have t := Frogmouth.weighted_depth h a
  have r := Nat.mul_le_mul_left (2*k) (global_bound h)
  grind

theorem degree {k : Nat} (h : Double L) (a : Frogmouth.Limited L k)
    (u : (3+10*k)*CometInd.edges L≤(12+24*k)*L.length) : 2^d≤L.length := by
  have t := eliminate h a
  have s := Nat.mul_le_mul_left (2^d) u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<36+42*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem universal (h : Double L)
    (u : (3+10*(d-1))*CometInd.edges L≤(12+24*(d-1))*L.length) : 2^d≤L.length :=
  degree h (Frogmouth.limit_of_sides fun _ _ _ _ _ p => by
    have := Frogmouth.mixed_common p;omega) u

theorem five (h : Double L) (a : Frogmouth.Limited L 4)
    (u : 2*CometInd.edges L≤5*L.length) : 2^d≤L.length :=
  degree h a (by omega)

end Ternary.Berrypecker
