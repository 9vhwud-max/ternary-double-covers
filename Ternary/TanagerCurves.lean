import Ternary.TanagerAxis
import Ternary.EgretEight

/-! Depth identities expanded in the first six and seven ranks. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

theorem g7 (h : Double L) :
    321*C L 0+258*C L 1+196*C L 2+136*C L 3+80*C L 4+32*C L 5=4374+64*dep L := by
  have p : ∀ i : Fin 8, curve 7 i.val =
      tariff 321 258 196 136 80 i.val+32*(if i.val=5 then 1 else 0) := by decide +kernel
  have f : (fun b : Box 7 => curve 7 (pairs b)) =
      fun b => tariff 321 258 196 136 80 (pairs b)+32*(if pairs b=5 then 1 else 0) := by
    funext b; exact p ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have t := Egret.curve7 h
  rw [f] at t
  simp only [tariff,total_plus,total_scale] at t
  exact t

theorem g8 (h : Double M) :
    769*C M 0+642*C M 1+516*C M 2+392*C M 3+272*C M 4+160*C M 5+64*C M 6=
    13122+128*dep M := by
  have p : ∀ i : Fin 9, curve 8 i.val = tariff 769 642 516 392 272 i.val+
      160*(if i.val=5 then 1 else 0)+64*(if i.val=6 then 1 else 0) := by decide +kernel
  have f : (fun b : Box 8 => curve 8 (pairs b)) =
      fun b => tariff 769 642 516 392 272 (pairs b)+
        160*(if pairs b=5 then 1 else 0)+64*(if pairs b=6 then 1 else 0) := by
    funext b; exact p ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have t := depth_total h (by have := Egret.eight M h; omega) (by decide +kernel)
  rw [f] at t
  simp only [tariff,total_plus,total_scale] at t
  exact t

end Ternary.Tanager
