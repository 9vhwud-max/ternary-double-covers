import Ternary.LobeliaSortedRelabel

/-! The complete sorted score in terms of three packed sheets. -/
namespace Ternary.LobeliaSorted
open Cycle Lift
set_option maxHeartbeats 16950000
set_option maxRecDepth 16956

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
def testFee (a b c : Nat) : Bool :=
  let A := readPage a
  let B := readPage b
  let C := readPage c
  !ready (combine (combine A B) C) ||
    Nat.ble (81*fund) (allSum (assemble A B C))

def branchFee (s u v w : Nat) : Bool :=
  (cards u s).all fun a => !ready (readPage a) ||
    (cards v s).all fun b => !ready (combine (readPage a) (readPage b)) ||
      (cards w s).all (testFee a b)

def rangeFee (u v w : Nat) : Bool :=
  (List.range 16).all fun s => branchFee s u v w

theorem checkedFee {a b c u v w : Nat} (book : rangeFee u v w=true) {s : Nat} (hs : s<16)
    (ha : a∈cards u s) (hb : b∈cards v s) (hc : c∈cards w s)
    (r : Ordered (readPage a)) (t : Ordered (combine (readPage a) (readPage b)))
    (z : Ordered (combine (combine (readPage a) (readPage b)) (readPage c))) :
    81*fund ≤
      allSum (assemble (readPage a) (readPage b) (readPage c)) := by
  have he := List.all_eq_true.mp book s (List.mem_range.mpr hs)
  have hf := List.all_eq_true.mp he a ha
  simp only [ready_of _ r,Bool.not_true,Bool.false_or] at hf
  have hg := List.all_eq_true.mp hf b hb
  simp only [ready_of _ t,Bool.not_true,Bool.false_or] at hg
  have hh := List.all_eq_true.mp hg c hc
  simpa only [testFee,ready_of _ z,Bool.not_true,Bool.false_or,Nat.ble_eq] using hh

end Ternary.LobeliaSorted
