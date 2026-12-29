import Ternary.TrumpeterConflict

/-! Only one edge of a pentagon can see conflicting apices. -/
namespace Ternary.Trumpeter
open Lower Chart
set_option maxHeartbeats 3930000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
noncomputable def fee (L : List (Box d)) (x : Window d) (a b : Box d) : Nat :=
  if Clash L x a b then 1 else 0

theorem single_bill (h : CometCore.Twice L) (v : Five L x) (k : Ring L x a b c r s) :
    fee L x a b + fee L x b c + fee L x c r + fee L x r s + fee L x s a ≤ 1 := by
  have f := excluded h v k
  have g := excluded h v k.turn
  have i := excluded h v k.turn.turn
  have j := excluded h v k.turn.turn.turn
  have l := excluded h v k.turn.turn.turn.turn
  simp only [fee]
  split <;> split <;> split <;> split <;> split <;> simp_all

end Ternary.Trumpeter
