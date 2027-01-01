import Ternary.AsphodelEvennessTransfer

/-! The additional hypotheses on four-symbol lines. -/
namespace Ternary.AsphodelTrit
open Cycle Lift
set_option maxHeartbeats 16550000
set_option maxRecDepth 16556

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
/-- No heavy window, and every odd line misses its star. -/
structure Upright (L : List (Box d)) : Prop where
  exactTwo : Double L
  ceiling : ∀ v, countAt L v≤2
  face : ∀ v i, oddRow L v i → countAt L (put v i none)=0 ∧
    ∀ x : Ink, countAt L (child v i x)=2

structure On (L : List (Box d)) (v : Window d) (i : Fin d) : Prop where
  letter : axis v i≠none
  odd : oddRow L v i

theorem On.ink (p : On L v i) : ∃ x, axis v i=some x :=
  Option.ne_none_iff_exists'.mp p.letter

theorem On.change (p : On L v i) (a : Ink) : On L (child v i a) i :=
  ⟨by simp [child_axis],(unchanged _ _ _ _).mpr p.odd⟩

end Ternary.AsphodelTrit
