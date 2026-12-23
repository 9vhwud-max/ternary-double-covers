import Ternary.QuillScan

/-! Identification of each near-optimal table with an indexed entry.
The catalogue order and the index permutation are both checked. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

set_option maxHeartbeats 32000000
set_option synthInstance.maxSize 512

theorem catalogue_match :
    Aster.catalogue.all (fun x => (badges.map Prod.fst).contains x) = true := by
  decide +kernel

theorem slot_match :
    badges.all (fun t => (orbit t.1).all (fun x =>
      decide (slot x < t.2) && (item (slot x) == pack x))) = true := by
  decide +kernel

theorem locate {x : P4} (h : x ∈ Aster.tables) :
    ∃ t ∈ badges, x ∈ orbit t.1 ∧ slot x < t.2 ∧ item (slot x) = pack x := by
  obtain ⟨y,g,e⟩ := List.mem_flatMap.mp h
  obtain ⟨t,a,rfl⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp catalogue_match y g))
  have b := List.all_eq_true.mp (List.all_eq_true.mp slot_match t a) x e
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  exact ⟨t,a,e,b⟩

end Ternary.Quill
