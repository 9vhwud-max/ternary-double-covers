import Ternary.MaskPressNecessary
import Ternary.JackbirdUpper

/-! Ordered cartesian products and their resource counts. -/
namespace Ternary.ForkCells
open Cycle Lift
set_option maxHeartbeats 9200000
set_option maxRecDepth 9206

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
def rect (U : List α) (V : List β) : List (α × β) :=
  U.flatMap fun u => V.map (fun v => (u,v))

theorem cons (u : α) (U : List α) (V : List β) :
    rect (u::U) V=V.map (fun v => (u,v))++rect U V := rfl

theorem length (U : List α) (V : List β) :
    (rect U V).length=U.length*V.length := by
  induction U with
  | nil => simp [rect]
  | cons u U ih => rw [cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem member {U : List α} {V : List β} {a : α} {b : β} :
    (a,b)∈rect U V ↔ a∈U ∧ b∈V := by
  simp [rect]

theorem image (U : List α) (V : List β) (p : α → γ) {δ : Type}
    (q : β → δ) :
    (rect U V).map (fun z => (p z.1,q z.2))=rect (U.map p) (V.map q) := by
  induction U with
  | nil => rfl
  | cons u U ih =>
    rw [cons,List.map_append,ih,List.map_cons,cons]
    simp [List.map_map,Function.comp_def]

end Ternary.ForkCells
