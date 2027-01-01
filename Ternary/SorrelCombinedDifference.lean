import Ternary.SorrelReductionBill

/-! Comparing two arrays from an error band. -/
namespace Ternary.SorrelCombined
open Cycle Lift
set_option maxHeartbeats 14470000
set_option maxRecDepth 14476

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelPanel (half halves)
variable {r t j : Nat} {z : Rat}
open SorrelRange (pass)
open SorrelColumn
open SorrelSum (tot)
open SorrelCorner (Bitset choices sets deg emptySet evalQ)
open SorrelPrice (moment)
open SorrelTransfer (probe Band)
open SorrelSigned (cap capPos capLe)
variable {k : Rat} {U V : Bitset → Rat} {R : Nat}
open SorrelOrigin (weight)
theorem subtract (n R : Nat) (k : Rat) (U V : Bitset → Rat) :
    probe (sets n) (weight k n) (fun v => U v-V v) R=
    probe (sets n) (weight k n) U R-probe (sets n) (weight k n) V R := by
  unfold probe
  rw [←SorrelSum.minus]
  apply SorrelSum.same
  intro v _
  grind

theorem trap (h : Band (sets n) (weight k n) (fun v => U v-V v) R a)
    (p : 0≤a) (q : tot (sets n) (fun v => U v-V v)=0) :
    probe (sets n) (weight k n) U R ≤ probe (sets n) (weight k n) V R+9^R*a := by
  have v := (SorrelTransfer.lift h p q).2
  rw [subtract] at v
  grind

end Ternary.SorrelCombined
