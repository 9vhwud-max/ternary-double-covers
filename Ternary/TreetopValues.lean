import Ternary.TreetopRotate

/-! One value cannot occur at two positions of the cycle. -/
namespace Ternary.Treetop
open Lower Chart
set_option maxHeartbeats 3910000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem Ring.different (k : Ring L x a b c r s) (v : Five L x) :
    a≠b ∧ a≠c ∧ a≠r ∧ a≠s := by
  have n := k.inside.1
  have w := off v.1 n
  have l := k.turn.chord v
  have p := k.turn.turn.chord v
  obtain ⟨_,i,_,_,_,j⟩ := k
  rw [litSwap x a b] at i
  rw [litSwap x c s] at p
  refine ⟨?_,?_,?_,?_⟩
  · rintro rfl;omega
  · rintro rfl;omega
  · rintro rfl;omega
  rintro rfl;omega

end Ternary.Treetop
