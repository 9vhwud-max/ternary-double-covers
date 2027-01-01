import Ternary.LobeliaProfileTariff

/-! Light-cell prices by exact page vacancies. -/
namespace Ternary.LobeliaRates
open Cycle Lift
set_option maxHeartbeats 16880000
set_option maxRecDepth 16886

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
def pale (m x y e : Nat) : Nat :=
  if m=2 then (if x=2 then (if y=2 then (if e=5 then 123946 else 0) else 0) else 0) else
  if m=3 then (if x=2 then (if y=3 then (if e=3 then 21302 else 0) else 0) else 0) else
  if m=4 then (if x=2 then (if y=3 then (if e=1 then 191584 else 0) else if y=4 then (if e=2 then 184862 else if e=3 then 129320 else 0) else 0) else if x=3 then (if y=3 then (if e=1 then 314 else 0) else 0) else 0) else
  if m=5 then (if x=2 then (if y=5 then (if e=1 then 372828 else 0) else 0) else if x=3 then (if y=3 then (if e=0 then 176028 else 0) else if y=4 then (if e=0 then 160886 else 0) else 0) else 0) else
  if m=6 then (if x=2 then (if y=3 then (if e=1 then 137612 else 0) else if y=4 then (if e=1 then 24920 else 0) else if y=5 then (if e=1 then 17076 else 0) else if y=6 then (if e=1 then 202544 else if e=2 then 94238 else 0) else 0) else if x=3 then (if y=3 then (if e=0 then 21026 else 0) else if y=5 then (if e=0 then 24316 else 0) else 0) else if x=4 then (if y=4 then (if e=0 then 38860 else if e=1 then 68028 else 0) else 0) else 0) else 0

set_option maxHeartbeats 26000000 in
theorem pale_cap (m x y e : Nat) : pale m x y e ≤ 372828 := by
  unfold pale
  have branch {q : Prop} [Decidable q] {a b : Nat} (h : a≤372828) (k : b≤372828) : (if q then a else b) ≤372828 := by
    split <;> assumption
  repeat' first | apply branch | decide

end Ternary.LobeliaRates
