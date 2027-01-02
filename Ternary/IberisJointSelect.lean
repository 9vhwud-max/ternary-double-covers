import Ternary.IberisJointOrder

/-! Both directions together give a loopless graph with priced rows. -/
namespace Ternary.IberisJoint
open Cycle Lift
set_option maxHeartbeats 18720000
set_option maxRecDepth 18726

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
theorem simple (v : Bool) (p : 0<h) (r : 0<R) (n : Nat) :
    Simple (α:=Box n) (join v h R) := by
  constructor
  · intro B
    have z := Nat.mul_pos p r
    simp [join,rule,GentianBalance.reflexive,show ¬h*R≤0 by omega]
  · intro B C u
    exact criterion.mpr (criterion.mp u).symm

theorem eligible (A : List (Box n)) (B : Box n) (v : Bool) (h R : Nat) :
    Signal v h 1 R B (A.filter (join v h R B)) := by
  intro C u
  rw [Nat.one_mul]
  exact (criterion.mp (List.mem_filter.mp u).2).1

end Ternary.IberisJoint
