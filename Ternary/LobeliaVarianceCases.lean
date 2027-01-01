import Ternary.LobeliaPositionMeter

/-! Separate the bad diagonals from the distinct directions. -/
namespace Ternary.LobeliaVariance
open Cycle Lift
set_option maxHeartbeats 17090000
set_option maxRecDepth 17096

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
open LobeliaPosition
variable (P : Field L J)

theorem all_three (hi : i∈J) (hj : j∈J) (hk : k∈J) :
    3*P.sum (fun _ => fund) ≤ P.sum (fun w => cycle3 (payAt L w) i j k)+
      repeats i j k * (3783246*P.sum (halfAt L)) := by
  by_cases e : i=j ∨ i=k ∨ j=k
  · have hb := Nat.mul_le_mul_right (3783246*P.sum (halfAt L)) ((repetitions i j k).mpr e)
    have := one_bill P hi hj hk
    have := one_bill P hj hk hi
    have := one_bill P hk hi hj
    simp only [cycle3,P.add]
    omega
  have a := P.le (fun _ h => LobeliaBoundaries.distinct h hi hj hk (by grind) (by grind) (by grind))
  simp only [on_three,P.mul,P.shift k hk,P.shift j hj,P.shift i hi] at a
  omega

end Ternary.LobeliaVariance
