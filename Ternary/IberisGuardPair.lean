import Ternary.IberisSignsTail

/-! Each ordered co-mark satisfies two inequalities off the union event. -/
namespace Ternary.IberisGuard
open Cycle Lift
set_option maxHeartbeats 18760000
set_option maxRecDepth 18766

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
open IberisSelect
open IberisSort
open IberisBudget
open IberisInterest
open IberisCarry
open IberisLedger
variable {G : Box n → Box n → Bool}
open IberisTrust
open HyacinthRow (Simple)
open HyacinthIncident (Event)
open GentianVolume (volume)
open IberisWhole
variable {h : Nat} {x : Window n}
open IberisJoint
open IberisSimple
open FuchsiaSpread
open IberisRegular
open IberisSigns
def Guard (h R : Nat) (A : List (Box n)) (x : Window n) :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 → pairs B≤pairs C →
    contrary B C<h*(2*loss C B+R) ∧ loss B C<h*(2*contrary B C+R)

theorem pair (p : ¬Check h R A x) : Guard h R A x := by
  intro B u C w b c i
  constructor
  · exact Nat.lt_of_not_le (fun f => p (Or.inl ⟨B,u,C,w,b,c,(forward i).mpr f⟩))
  · exact Nat.lt_of_not_le (fun f => p (Or.inr ⟨B,u,C,w,b,c,(backward i).mpr f⟩))

end Ternary.IberisGuard
