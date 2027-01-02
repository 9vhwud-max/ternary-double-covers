import Ternary.HyacinthBalanceLimit

/-! Sort a finite list into increasing integral price levels without dropping repeats. -/
namespace Ternary.IberisOrder
open Cycle Lift
set_option maxHeartbeats 18550000
set_option maxRecDepth 18556

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
def slab (f : α → Nat) (k : Nat) (U : List α) :=
  U.filter (fun c => decide (f c=k))

def sweep (f : α → Nat) (U : List α) : Nat → List α
  | 0 => slab f 0 U
  | k+1 => sweep f U k ++ slab f (k+1) U

theorem layer : b∈slab f k U ↔ b∈U ∧ f b=k := by
  simp [slab]

end Ternary.IberisOrder
