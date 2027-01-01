import Ternary.LobeliaPairedTable

/-! Read the table before the simultaneous permutation. -/
namespace Ternary.LobeliaCells
open Cycle Lift
set_option maxHeartbeats 16910000
set_option maxRecDepth 16916

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
variable {A B : List LetterPair}

theorem pair_lower (h : Shared A B) (m : A.length+B.length≤6)
    (test : auditTwo A.length B.length=true) :
    matrix (area (shade2 (sheet A))) A.length B.length ≤
      pageCost (A.length+B.length) (sheet A) (sheet B) := by
  obtain ⟨s,t,r,v,_⟩ := order_triple (sheet A) (sheet B) (fun _ _ => 0)
    (fun i j => Nat.le_trans (layer_bound _ i j) (by omega)) (fun _ _ => by decide)
  have hb := renamed_card s t B
  have eq : keyOf (sheet (renameWords s t B))=keyOf (sheet (renameWords s t A)) :=
    congrArg tag (Eq.symm (h.rename s t))
  rw [eq] at hb
  have hu := inspect_pair test (key_bound _) (renamed_card s t A) hb
  rw [renamed_restore s t A (by omega),renamed_restore s t B (by omega),
    moved_cost,show shade2 (relabel s t (sheet A))=relabel s t (shade2 (sheet A)) from rfl,
    change_area] at hu
  exact hu r v

end Ternary.LobeliaCells
