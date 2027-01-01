import Ternary.AsphodelMarksWidth

/-! Each surviving triple comes from three selected lines. -/
namespace Ternary.AsphodelPaths
open Cycle Lift
set_option maxHeartbeats 15810000
set_option maxRecDepth 15816

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
noncomputable def survivor (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (b : Box d) (i : Fin d) : Triple d :=
  fun k l m => slot L R z k * slot L R z l * slot L R z m *
    test (Common L R q t z b k l m i)

theorem keep_one (p : Common L R q t z b k l m i) :
    survivor L R q t z b i k l m=1 := by
  unfold survivor
  rw [(supports p.first.toChosen).1,(supports p.second.toChosen).1,
    (supports p.third.toChosen).1,yes p]

end Ternary.AsphodelPaths
