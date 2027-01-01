import Ternary.FreesiaTailCostPrice

/-! A dimension threshold that makes one term absorbable. -/
namespace Ternary.FreesiaTailCost
open Cycle Lift
set_option maxHeartbeats 17520000
set_option maxRecDepth 17526

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
open FreesiaIndex
open FreesiaLimit
open FreesiaExact
open FreesiaGain
theorem isolate {V : Nat} (hd : 0<d) (h : V*d*M≤B*(T*M+U*(d*H)))
    (t : 2*B*T≤V*d) : V*M≤2*B*U*H := by
  have a := Nat.mul_le_mul_right M t
  apply Nat.le_of_mul_le_mul_left _ hd
  grind

def tariff (r a : Nat) :=
  (FreesiaIndex.weight r*a)^exponent r * FreesiaRank.factor r 2

end Ternary.FreesiaTailCost
