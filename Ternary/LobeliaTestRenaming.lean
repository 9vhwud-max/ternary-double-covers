import Ternary.LobeliaSortedAudit

/-! The sheet entries fit even at total length nine. -/
namespace Ternary.LobeliaTest
open Cycle Lift
set_option maxHeartbeats 16960000
set_option maxRecDepth 16966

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
open LobeliaSorted
theorem permFee (s t : Order3) (A B C : Map2) :
    allSum (assemble (relabel s t A) (relabel s t B) (relabel s t C)) =
    allSum (assemble A B C) :=
  total_move s t sameLabels (assemble A B C)

variable {A B C : List LetterPair}

theorem before_sort (ab : Shared A B) (bc : Shared B C)
    (m : A.length≤8 ∧ B.length≤8 ∧ C.length≤8)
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

end Ternary.LobeliaTest
