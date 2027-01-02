import Ternary.IberisPrefixAppend

/-! A final price layer cannot increase the whole-list saving. -/
namespace Ternary.IberisQuota
open Cycle Lift
set_option maxHeartbeats 18590000
set_option maxRecDepth 18596

open Lower Chart
open GentianLedger (whole advance kept)
open HyacinthAtom (debit)
variable {α : Type} {b : α} {U V : List α} {f : α → Nat}
variable {k H : Nat}
open IberisOrder
open IberisWeave
open IberisFinal
open IberisPrefix
theorem drop (H : Nat) (U : List α) (p : ∀ b∈U, f b≤k) (h : ∀ b∈V, f b=k) :
    k*debit H (U++V).length + whole H U f ≤
    k*debit H U.length + whole H (U++V) f := by
  unfold whole debit
  by_cases w : (U++V).length≤H
  · have u : U.length≤H := by rw [List.length_append] at w; omega
    have a : total (U++V) f=total U f+total V f := by
      rw [total,total,total,List.map_append,List.sum_append]
    rw [ite_eq_left w,ite_eq_left w,ite_eq_left u,ite_eq_left u,a,flat h,
      List.length_append,Nat.mul_add]
    omega
  rw [ite_eq_right w,ite_eq_right w,Nat.mul_zero]
  have := GentianLedger.total_limit U f p
  split <;> omega

end Ternary.IberisQuota
