import Ternary.PrimroseGuardSafe

/-! Bound the total special count at the middle size. -/
namespace Ternary.PrimroseGuard
open Cycle Lift
set_option maxHeartbeats 23370000
set_option maxRecDepth 23376

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
theorem transfer (h : Rail 2 C X Y) (e : Y.length=2^C.length)
    (l : Delayed (2^C.length) 1 k Y (special C)) :
    2^k*total Y (special C) ≤ (2^k+1)*(2^C.length*2^C.length) := by
  have t := cube (safe h e l)
  rwa [NerineWide.length,e] at t

end Ternary.PrimroseGuard
