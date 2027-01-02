import Ternary.PrimrosePartialMiddle

/-! Full cost when no special selection doubles. -/
namespace Ternary.PrimrosePartial
open Cycle Lift
set_option maxHeartbeats 23390000
set_option maxRecDepth 23396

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
open PrimroseGuard
open PrimroseCancel
theorem plain (h : Block 2 C X Y) (e : Y.length=2^C.length)
    (l : ¬Doubles Y (special C)) : 2^C.length ≤ X.length := by
  have w := safe h.1 e (k:=0) (fun _ _ _ => Nat.zero_le _)
  have v := quiet w l
  rw [NerineWide.length,e] at v
  exact base (Nat.pow_pos (by decide)) (OleariaSum.area h) v

end Ternary.PrimrosePartial
