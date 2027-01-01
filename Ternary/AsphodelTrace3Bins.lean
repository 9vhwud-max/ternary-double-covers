import Ternary.AsphodelCoverForced

/-! Partition selected columns by a destination colour. -/
namespace Ternary.AsphodelTrace3
open Cycle Lift
set_option maxHeartbeats 16190000
set_option maxRecDepth 16196

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
noncomputable def cell (L : List (Box d)) (R : Nat) (v : Window d) (k : Fin d)
    (s : Bool) (i : Fin d) :=
  if colour L v i k=s then slot L R v i else 0

theorem split_degree (L : List (Box d)) (R : Nat) (v : Window d) (k : Fin d) :
    loadR L R v=sumI (cell L R v k false)+sumI (cell L R v k true) := by
  rw [loadR,←sumI_add]
  apply axis_eq
  intro i
  unfold cell
  cases colour L v i k <;> simp

end Ternary.AsphodelTrace3
