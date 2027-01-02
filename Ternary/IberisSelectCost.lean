import Ternary.IberisAnchorCeiling

/-! Two ways of summing prices inside an anchor. -/
namespace Ternary.IberisSelect
open Cycle Lift
set_option maxHeartbeats 18640000
set_option maxRecDepth 18646

open Lower Chart
open HyacinthAtom (debit)
open GentianLedger (whole kept advance)
open GentianZone (within)
open GentianChannels (span)
open GentianVariance (singles)
open IberisOrder IberisWeave IberisFinal IberisPrefix IberisQuota IberisAmount
variable {n H R S l a k : Nat} {v : Bool} {B C : Box n} {U A : List (Box n)}
variable {f g : Box n → Nat}
open IberisAnchor
def tax (H : Nat) (B : Box n) (U : List (Box n)) (f : Box n → Nat) :=
  within B (fun x => whole H (units U x) f)

def due (H : Nat) (B : Box n) (U : List (Box n)) (f : Box n → Nat) :=
  within B (fun x => advance H (units U x) f)

theorem due_zero (H : Nat) (B : Box n) (e : ∀ C∈U, f C=0) : due H B U f=0 := by
  have z (x : Window n) : advance H (units U x) f=0 := by
    rw [flat_take (V:=units U x) (fun C u => e C (List.mem_filter.mp u).1),Nat.zero_mul]
  simp only [due,z,GentianWeights.weight,Nat.zero_mul]

end Ternary.IberisSelect
