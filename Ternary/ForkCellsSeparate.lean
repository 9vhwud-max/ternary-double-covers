import Ternary.ForkCellsProduct

/-! Repetition-free rectangular products of two lists. -/
namespace Ternary.ForkCells
open Cycle Lift
set_option maxHeartbeats 9200000
set_option maxRecDepth 9206

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
theorem distinct {U : List α} {V : List β} (a : U.Nodup) (b : V.Nodup) :
    (rect U V).Nodup := by
  induction U with
  | nil => exact List.nodup_nil
  | cons u U ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp a
    rw [cons]
    apply Maskedowl.seam _ (ih m)
    · intro z s t
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp s
      exact n (member.mp t).1
    exact List.Pairwise.map (fun v => (u,v)) (fun _ _ h g => h (Prod.mk.inj g).2) b

theorem single (a : α) (b : β) : rect [a] [b]=[(a,b)] := rfl

theorem places {U : List α} {V : List β} {a : α} {b : β}
    (p : a∈U) (q : b∈V) : (a,b)∈rect U V :=
  member.mpr ⟨p,q⟩

end Ternary.ForkCells
