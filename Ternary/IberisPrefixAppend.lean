import Ternary.IberisPrefixFlat

/-! Exact change of the cost of the first entries under concatenation. -/
namespace Ternary.IberisPrefix
open Cycle Lift
set_option maxHeartbeats 18580000
set_option maxRecDepth 18586

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
open IberisFinal
theorem append (H : Nat) (U : List α) (h : ∀ b∈V, f b=k) :
    k*kept H (U++V)+advance H U f=k*kept H U+advance H (U++V) f := by
  have z := flat_take h (H-U.length)
  unfold advance kept at z ⊢
  rw [List.take_append,List.length_append]
  have s : total (U.take H ++ V.take (H-U.length)) f =
      total (U.take H) f + total (V.take (H-U.length)) f := by
    rw [total,total,total,List.map_append,List.sum_append]
  rw [s,z,Nat.mul_add]
  omega

end Ternary.IberisPrefix
