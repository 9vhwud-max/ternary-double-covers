import Ternary.CassowaryOrder

/-! Testing one representative ordering of every low-mass list. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
def assemble (A B C : Map2) : Map3 :=
  fun x y z => tripleAt (joinPage B C x y) (joinPage C A x y) (joinPage A B x y) z

def subject (F : Map3) := 81*base+77*volume3 F

def cubeAudit (a b c : Nat) : Bool :=
  let A := readPage a
  let B := readPage b
  let C := readPage c
  !ready (combine (combine A B) C) ||
    Nat.ble (subject (assemble A B C)) (energy (assemble A B C))

def branch (s u v w : Nat) : Bool :=
  (cards u s).all fun a => !ready (readPage a) ||
    (cards v s).all fun b => !ready (combine (readPage a) (readPage b)) ||
      (cards w s).all (cubeAudit a b)

def check3 (u v w : Nat) : Bool :=
  (List.range 16).all fun s => branch s u v w

theorem audited_cube {a b c u v w : Nat} (book : check3 u v w=true) {s : Nat} (hs : s<16)
    (ha : a∈cards u s) (hb : b∈cards v s) (hc : c∈cards w s)
    (r : Ordered (readPage a)) (t : Ordered (combine (readPage a) (readPage b)))
    (z : Ordered (combine (combine (readPage a) (readPage b)) (readPage c))) :
    subject (assemble (readPage a) (readPage b) (readPage c)) ≤
      energy (assemble (readPage a) (readPage b) (readPage c)) := by
  have he := List.all_eq_true.mp book s (List.mem_range.mpr hs)
  have hf := List.all_eq_true.mp he a ha
  simp only [ready_of _ r,Bool.not_true,Bool.false_or] at hf
  have hg := List.all_eq_true.mp hf b hb
  simp only [ready_of _ t,Bool.not_true,Bool.false_or] at hg
  have hh := List.all_eq_true.mp hg c hc
  simpa only [cubeAudit,ready_of _ z,Bool.not_true,Bool.false_or,Nat.ble_eq] using hh

def sameLabels : Order3 where
  atOld := fun x => x
  inj := id

theorem sort_assemble (s t : Order3) (A B C : Map2) :
    energy (assemble (relabel s t A) (relabel s t B) (relabel s t C)) =
    energy (assemble A B C) :=
  change_energy s t sameLabels (assemble A B C)

theorem sort_subject (s t : Order3) (A B C : Map2) :
    subject (assemble (relabel s t A) (relabel s t B) (relabel s t C)) =
    subject (assemble A B C) := by
  have hp (z : Ink) : pageZ (assemble (relabel s t A) (relabel s t B) (relabel s t C)) z =
      relabel s t (pageZ (assemble A B C) z) := rfl
  simp only [subject,volume3,hp,change_area]

variable {A B C : List LetterPair}

theorem small_sorted (ab : Shared A B) (bc : Shared B C)
    (m : A.length+B.length+C.length≤8)
    (test : check3 A.length B.length C.length=true) :
    subject (assemble (sheet A) (sheet B) (sheet C)) ≤
      energy (assemble (sheet A) (sheet B) (sheet C)) := by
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
  have hu := audited_cube test (key_bound _) (renamed_card s t A) hb hc
  rw [renamed_restore s t A (by omega),renamed_restore s t B (by omega),
    renamed_restore s t C (by omega),sort_subject,sort_assemble] at hu
  exact hu r v w

end Ternary.Cassowary
