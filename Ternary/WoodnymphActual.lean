import Ternary.WoodnymphSample

/-! Two counts for a concrete mixed cover. -/
namespace Ternary.Woodnymph
open Cycle Lift
set_option maxHeartbeats 6540000
set_option maxRecDepth 6546

open Maskedowl Harlequin Stumpbill Queenbird Stripehead Wrenlet Rubythroat

theorem together : monochrome small_tree 3 four := by
  intro p hp q hq
  obtain ⟨up,zp⟩ := part_mem hp
  obtain ⟨uq,zq⟩ := part_mem hq
  exact ⟨by_residue ((part_mem up).2.trans (part_mem uq).2.symm),
         by_residue (zp.trans zq.symm)⟩

theorem actual : Built 7 16 4 := by
  obtain ⟨v,w⟩ := ready
  have n := separate small_tree.box small_tree.keys (fun x => Nat.le_of_eq (v.tiles x))
  have a : four.Nodup := (n.filter _).filter _
  have p := Wrenlet.pack v w a together (fun _ e => (part_mem (part_mem e).1).1)
  rw [counts.1,counts.2] at p
  exact p

theorem seven : ∃ S M : List (Box 7), S.length = 20 ∧ M.length = 112 ∧
    ∀ x, tally S x + 2*tally M x = 2 := by
  obtain ⟨S,M,j,k,m⟩ := actual
  exact ⟨S,M,j,by omega,m⟩

end Ternary.Woodnymph
