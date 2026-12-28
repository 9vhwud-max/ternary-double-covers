import Ternary.WoodcockPure

/-! Cost-minimality from parity pressure through thirteen. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- No representation of the same point multiplicities costs less.
The reduction tests below are independent of the size or the price table. -/
def Minimal (A : List (Box d)) :=
  Twice A ∧ ∀ B P : List (Box d), B.length+P.length<A.length →
    (∀ t, tally A t=tally B t+2*tally P t) → False

theorem minimal (p : Twice A) (s : A.length≤13)
    (g : 2^d*A.length≤CometCore.weight A) : Minimal A := by
  refine ⟨p,fun B P l r => ?_⟩
  have u : Twice B := fun t => by have := p t;have := r t;omega
  have a := Shearwater.replacement r
  have b := (Shearwater.twelve d B u (by omega)).1
  have t := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos d)
  rw [Nat.mul_add] at t
  omega

end Ternary.Woodcock
