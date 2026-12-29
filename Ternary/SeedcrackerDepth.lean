import Ternary.FlowerpiercerDegree

/-! Interpolate the seven-window price with the mixed-edge entropy bound. -/
namespace Ternary.Seedcracker
open Lower Chart
set_option maxHeartbeats 4160000
set_option maxRecDepth 4166

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
theorem eliminate {k : Nat} (h : Double L) (a : Frogmouth.Limited L k) :
    (12+18*k)*4^d+4*k*DawnCut.pairsSaved L+2*k*census 1 1 (Flowerpiercer.surplus L) ≤
      2^d*((8+8*k)*L.length+(1+4*k)*CometInd.edges L) := by
  have t := Frogmouth.weighted_depth h a
  have r := Nat.mul_le_mul_left (2*k) (Flowerpiercer.global_bound h)
  grind

theorem degree {k : Nat} (h : Double L) (a : Frogmouth.Limited L k)
    (u : (1+4*k)*CometInd.edges L≤(4+10*k)*L.length) : 2^d≤L.length := by
  have t := eliminate h a
  have s := Nat.mul_le_mul_left (2^d) u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<12+18*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind

theorem universal (h : Double L)
    (u : (1+4*(d-1))*CometInd.edges L≤(4+10*(d-1))*L.length) : 2^d≤L.length :=
  degree h (Frogmouth.limit_of_sides fun _ _ _ _ _ p => by
    have := Frogmouth.mixed_common p;omega) u

theorem one (h : Double L) (a : Frogmouth.Limited L 1)
    (u : 5*CometInd.edges L≤14*L.length) : 2^d≤L.length := degree h a u

end Ternary.Seedcracker
