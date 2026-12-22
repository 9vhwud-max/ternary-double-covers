import Ternary.HaloClipExcess

/-! The threshold-seven specialization in terms of the measured shortage. -/
namespace Ternary.HaloClip
open Lower Chart DawnMix EmberPattern FlarePick GaleTie
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

theorem seventh (A M : List (Box (d+3))) :
    7*4^d + high 7 A M = 2^d*(A.length+M.length)+Gale.shortage A M := by
  have e (x : Window d) : 7+(qty A M x-7) = qty A M x+(7-qty A M x) := by omega
  have a := congrArg (census 1 1) (funext e)
  rw [census_add,census_const,census_add,quantity] at a
  exact a

theorem general (lo : Floor (d+2)) (h : Mixed A M) (y : Nat) :
    58480*y*d*4^d ≤ 7360*y*d*2^d*(A.length+M.length) + 400*y*d*Gale.shortage A M +
    (23316*d+25984+7260*y*y)*4^d+1920*y*d*2^d*(rare A+rare M) := by
  have := threshold lo h 7 y
  have := congrArg (fun z => 400*y*d*z) (seventh A M)
  grind

end Ternary.HaloClip
