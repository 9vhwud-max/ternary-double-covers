import Ternary.SorrelHashlessSymmetric
import Ternary.Chart

/-! The three dyadic scales for a strict common-mark gap. -/
namespace Ternary.FuchsiaBasis
open Cycle Lift
set_option maxHeartbeats 17540000
set_option maxRecDepth 17546

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
def K : Nat := 2^70
def P : Nat := 2^36
def Q : Nat := 2^67
def delta : Rat := 1/K
def z : Rat := 1+delta
def step : Rat := (P:Rat)*delta
def tilt : Rat := 2*step+2*step^2
def norm : Rat := 1+(shrink-1)*tilt

theorem one : 1≤z := by decide +kernel
theorem nz : 0≤z := by decide +kernel
theorem power (i : Nat) : 0≤z^i := Rat.pow_nonneg nz
theorem normPos : 0<norm := by decide +kernel

end Ternary.FuchsiaBasis
