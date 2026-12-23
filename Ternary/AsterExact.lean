import Ternary.AsterWitness

/-! Exact support-table and rank classifications at size 22. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

set_option synthInstance.maxSize 512
local instance : DecidableRel (fun u v : P4 => v ∉ orbit u) := fun u v =>
  inferInstanceAs (Decidable (¬v ∈ orbit u))

set_option maxHeartbeats 16000000 in
theorem different : catalogue.Pairwise (fun u v => v ∉ orbit u) := by
  decide +kernel

theorem iff_table {x : P4} : Occurs x ↔ x ∈ tables := by
  constructor
  · rintro ⟨_,h,m,rfl⟩
    exact upper h m
  intro r
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp r
  exact (transport h).mpr (witnessed hv)

/-- Orbits of support-count tables, not isomorphism classes of covers. -/
theorem twenty_two :
    catalogue.length = 23 ∧ catalogue.Pairwise (fun u v => v ∉ orbit u) ∧
    (∀ x : P4, Occurs x ↔ x ∈ tables) ∧ (∀ x ∈ catalogue, Occurs x) :=
  ⟨count,different,fun _ => iff_table,fun _ => witnessed⟩

def profiles : List Band := [
  (0,3,7,8,4),
  (0,3,9,5,5),
  (0,5,4,9,4),
  (0,5,6,6,5),
  (0,7,3,7,5),
  (0,9,0,8,5),
  (0,9,2,5,6),
  (2,0,8,8,4),
  (2,0,10,5,5),
  (2,8,0,6,6)]

theorem projected : (catalogue.map rank).eraseDups = profiles ∧ profiles.length = 10 := by
  decide +kernel

theorem exact_rank (r : Band) :
    (∃ L : List (Box 4), Double L ∧ L.length = 22 ∧ rank (table L) = r) ↔
      r ∈ profiles := by
  have ok : catalogue.all (fun x => profiles.contains (rank x)) = true ∧
      profiles.all (fun r => (catalogue.map rank).contains r) = true := by decide +kernel
  constructor
  · rintro ⟨L,h,m,rfl⟩
    obtain ⟨x,hx,u⟩ := List.mem_flatMap.mp (upper h m)
    rw [same_rank u]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp ok.1 _ hx)
  intro e
  obtain ⟨x,hx,t⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp ok.2 _ e))
  obtain ⟨A,g,l,rfl⟩ := witnessed hx
  exact ⟨A,g,l,t⟩

end Ternary.Aster
