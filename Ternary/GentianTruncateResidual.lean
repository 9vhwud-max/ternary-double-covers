import Ternary.GentianLedgerPayment

/-! The quota never increases the number of retained survivors. -/
namespace Ternary.GentianTruncate
open Cycle Lift
set_option maxHeartbeats 17900000
set_option maxRecDepth 17906

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
def residue (L : List α) (f : α → Nat) := total L (fun b => 1-f b)

theorem accounting (L : List α) (f : α → Nat) (h : ∀ b, f b≤1) :
    L.length=residue L f+total L f := by
  unfold residue
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [List.length_cons,total_cons]
    have := h b
    omega

theorem prefix_le (L : List α) (f : α → Nat) :
    residue (L.take H) f≤residue L f := by
  have e : residue L f=residue (L.take H) f+residue (L.drop H) f := by
    conv => lhs; rw [←List.take_append_drop H L]
    simp only [residue,total,List.map_append,List.sum_append]
  omega

end Ternary.GentianTruncate
