import Ternary.QuailBarrier
import Ternary.LyraQuote

/-! All optimized unit layers and the indicated scalar and low-rank rows in dimensions six to nine. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096


open Joint

def pulse (t k : Nat) := if k=t then 1 else 0

def need (d t : Nat) := allWeight d (fun j => 144*Lyra.G*pulse t j) 0

def ray (d t : Nat) := Lyra.budget d (pulse t)

theorem layers9 : ∀ t : Fin 10, 1*need 9 t.val ≤ dot9 (ray 9 t.val) := by
  decide +kernel

theorem layers8 : ∀ t : Fin 9, 27*need 8 t.val ≤ dot8 (ray 8 t.val) := by
  decide +kernel

theorem layers7 : ∀ t : Fin 8, 648*need 7 t.val ≤ dot7 (ray 7 t.val) := by
  decide +kernel

theorem layers6 : ∀ t : Fin 7, 13608*need 6 t.val ≤ dot6 (ray 6 t.val) := by
  decide +kernel

def pairRow (d k : Nat) := if k=0 then 3*d else if k=1 then 2*d+(if d%2=0 then 2 else 4)
  else if k=2 then 6 else 0

def evenRow (d k : Nat) := if k=0 then 3*(2*d-1) else if k=1 then 2*(2*d-1)
  else if k=2 then 12 else 0

theorem other_rows :
    504 ≤ dot9 (fun _ => 1) ∧
    27*270 ≤ dot8 (fun _ => 1) ∧ 648*145 ≤ dot7 (fun _ => 1) ∧
    13608*78 ≤ dot6 (fun _ => 1) ∧ 13608*751 ≤ dot6 (fun k => 6+k) ∧
    18*9 ≤ dot9 (pairRow 9) ∧ 27*(18*8) ≤ dot8 (pairRow 8) ∧
    648*(18*7) ≤ dot7 (pairRow 7) ∧ 13608*(18*6) ≤ dot6 (pairRow 6) ∧
    27*(18*15) ≤ dot8 (evenRow 8) ∧ 13608*(18*11) ≤ dot6 (evenRow 6) := by
  decide +kernel

end Ternary.Quail
