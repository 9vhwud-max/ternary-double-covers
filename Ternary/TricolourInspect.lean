import Ternary.TricolourMove

/-! A sorted test for small triples recovers the original three pages. -/
namespace Ternary.Tricolour
open Lower Chart
set_option maxHeartbeats 6280000
set_option maxRecDepth 6286

open Auk Eider Blackcap Cassowary
open Stiltfinch
open Dovelet
open Bricktail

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

theorem permFee (s t : Order3) (A B C : Map2) :
    allSum (assemble (relabel s t A) (relabel s t B) (relabel s t C)) =
    allSum (assemble A B C) :=
  total_move s t sameLabels (assemble A B C)

variable {A B C : List LetterPair}

theorem before_sort (ab : Shared A B) (bc : Shared B C)
    (m : A.length+B.length+C.length≤8)
    (test : rangeFee A.length B.length C.length=true) :
    81*fund ≤
      allSum (assemble (sheet A) (sheet B) (sheet C)) := by
  obtain ⟨s,t,r,v,w⟩ := order_triple (sheet A) (sheet B) (sheet C)
    (fun i j => Nat.le_trans (layer_bound _ i j) (by omega))
    (fun i j => Nat.le_trans (layer_bound _ i j) (by omega))
  have hb := renamed_card s t B
  have hc := renamed_card s t C
  have e : keyOf (sheet (renameWords s t B))=keyOf (sheet (renameWords s t A)) :=
    congrArg tag (Eq.symm (ab.rename s t))
  have f : keyOf (sheet (renameWords s t C))=keyOf (sheet (renameWords s t B)) :=
    congrArg tag (Eq.symm (bc.rename s t))
  rw [e] at hb
  rw [f,e] at hc
  have hu := checkedFee test (key_bound _) (renamed_card s t A) hb hc
  rw [renamed_restore s t A (by omega),renamed_restore s t B (by omega),
    renamed_restore s t C (by omega),permFee] at hu
  exact hu r v w

end Ternary.Tricolour
