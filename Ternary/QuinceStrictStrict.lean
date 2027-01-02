import Ternary.QuinceStrictExcess

/-! A simple dimension dependent margin. -/
namespace Ternary.QuinceStrict
open Cycle Lift
set_option maxHeartbeats 24520000
set_option maxRecDepth 24526

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
open QuinceVertex
open QuinceOrdinary
open QuinceCount
open QuinceTrace
open QuinceWeight
open QuinceMissing
open QuinceCopies
open QuincePair
open QuinceInclude
open QuinceCounts
open QuinceBalance
open QuinceWide
open QuinceSlack
open QuinceSupply
open QuinceDebt
open QuinceExchange
open PulsatillaMark (ticket)
open PulsatillaUpper (dist)
open QuinceEven
open QuinceDefect
open QuinceGap
open QuinceMixed
open QuinceValues
open QuinceTriple
open QuinceQuadratic
open QuinceGram
open QuinceLimit
open QuinceOrder
open QuinceInterval
open QuinceFinal
theorem margin (h : Double L) (b : extras L e≤crosses L e) :
    (d+4)*2^d+2*2^d<(d+4)*L.length := by
  have g := QuinceLimit.convert h b
  have p := Nat.two_pow_pos d
  have a : 2*2^d*(d+4)≤cap d*(L.length-2^d) := by
    rw [Nat.mul_sub]
    unfold reward bonus at g
    omega
  have v : 0<L.length-2^d := by
    by_cases z : L.length-2^d=0
    · rw [z,Nat.mul_zero] at a
      have t : 0<2*2^d*(d+4) := Nat.mul_pos (Nat.mul_pos (by decide) p) (by omega)
      omega
    omega
  have w : cap d<(d+4)*(d+4) := by unfold cap; grind
  have f := Nat.lt_of_le_of_lt a (Nat.mul_lt_mul_of_pos_right w v)
  rw [Nat.mul_comm, Nat.mul_assoc (d+4)] at f
  have y := Nat.lt_of_mul_lt_mul_left f
  rw [Nat.mul_sub] at y
  omega

end Ternary.QuinceStrict
