import Ternary.JasmineLowerAdd

/-! Integrate the two signs in a single recurrence. -/
namespace Ternary.JasmineLower
open Cycle Lift
set_option maxHeartbeats 19170000
set_option maxRecDepth 19176

open Lower Chart
open JasmineSignal JasmineScale JasminePrice
open GentianLedger (kept_eq)
open GentianVariance (singles)
open HyacinthVertex HyacinthSampling
variable {n r l j D c q H t : Nat} {B C : Box n} {A L : List (Box n)}
variable {g : Box n → Box n → Bool} {x : Window n}
open JasmineQuota
open JasmineCollect
open JasmineDrift JasmineTotal
open JasmineGrowth
open FuchsiaSelect (flag)
open FuchsiaLocal (part)
open GentianVolume (volume)
open HyacinthIncident (Event)
open HyacinthRow
open JasmineProduct
open JasmineBudget
open JasmineNext
open JasmineRaise
open JasmineLift
variable {g' : Box n → Box n → Bool}
open JasmineSurface
open JasmineReach
theorem mixed (p : Rows D c q g A) (p' : Rows D c q g' A)
    (h : 0<r) (u : r*(j+l)≤D) (t : n≤l*r^2) (w : 1≤q) (a : 1≤H) :
    Law q (2^j*c) (2*(n*(A.length*2^n))) H
      (K g A 1+K g' A 1) (V g A H+V g' A H) := by
  apply JasmineRelease.tail (C:=fun m => K g A m+K g' A m)
    (V:=fun m => V g A m+V g' A m) w a (add p p' h u t)
  intro m
  rw [rise,rise,Nat.add_add_add_comm]

end Ternary.JasmineLower
