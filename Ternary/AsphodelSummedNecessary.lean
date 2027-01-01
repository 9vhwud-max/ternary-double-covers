import Ternary.AsphodelSummedGain

/-! A necessary heavy fraction and the exact fifth-power endpoint. -/
namespace Ternary.AsphodelSummed
open Cycle Lift
set_option maxHeartbeats 16500000
set_option maxRecDepth 16506

open Lower Chart Plover Heron Pine Auk Brant
open AsphodelLow AsphodelTotal AsphodelDock AsphodelSource
open AsphodelGrade AsphodelLayer AsphodelLine
open Goosefinch (scratches scratch_bound)
variable {d M H R S t P A B C : Nat} {L : List (Box d)}
open AsphodelSweep
open AsphodelBill
open AsphodelClean
open AsphodelSteady
open AsphodelMixed
open AsphodelRemainder
open AsphodelMoment
open AsphodelCollect
open AsphodelBoundary
open AsphodelCombine
variable {q : Nat}
open AsphodelAbsorb
theorem required (h : Double L) (hq : 0<q) (e : q^5≤d)
    (small : 132*d*L.length<q*2^d) :
    mass L<q^4*haze L :=
  Nat.lt_of_not_ge fun b => Nat.not_le_of_gt small (saving h hq e b)

theorem at_fifth (h : Double L) (hq : 0<q) (e : q^5=d)
    (b : q^4*haze L≤mass L) :
    2^d ≤ 66*q^4*L.length :=
  precise h hq (Nat.le_of_eq e) b (Nat.pow_pos hq) (by grind)

end Ternary.AsphodelSummed
