import Ternary.SnowbirdTrees

/-! Joint integer prices for an actual mixed cover. -/
namespace Ternary.Snowbird
open Cycle Lift
set_option maxHeartbeats 6480000
set_option maxRecDepth 6486

open Maskedowl Stumpbill Queenbird Wrenlet Kingrail
variable {d h : Nat}

theorem mixed (h p t : Nat) :
    ∃ r b, Built (D (h+1)) r b ∧
      p*2^(h+1)*2^(h+1)*b + 2*t*2^(D (h+1)) ≤ 2*(p+t)*2^(h+1)*r := by
  obtain ⟨P,v,_,_,w,a⟩ := trees (h+1)
  exact Rubythroat.grant v w (half a) p t

theorem step_price (h y : Nat) (a : 32 ≤ y) :
    ∃ r b, Built (D (h+1)) r b ∧
      16*2^(h+1)*2^(h+1)*b + (y-32)*2^(D (h+1)) ≤ y*2^(h+1)*r := by
  obtain ⟨r,b,s,o⟩ := mixed h 32 (y-32)
  refine ⟨r,b,s,?_⟩
  rw [Nat.add_sub_of_le a] at o
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  calc
    _ = 32*2^(h+1)*2^(h+1)*b + 2*(y-32)*2^(D (h+1)) := by grind
    _ ≤ 2*y*2^(h+1)*r := o
    _ = _ := by grind

end Ternary.Snowbird
