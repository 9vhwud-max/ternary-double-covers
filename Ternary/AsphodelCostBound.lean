import Ternary.AsphodelHomeCube

/-! Summing ordered triples in a column. -/
namespace Ternary.AsphodelCost
open Cycle Lift
set_option maxHeartbeats 15830000
set_option maxRecDepth 15836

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
open AsphodelPaths
open AsphodelHome
noncomputable def height (L : List (Box d)) (R q : Nat) (t : Ink)
    (z : Window d) (b : Box d) (i : Fin d) :=
  sumI (marked L R q t z b i)

noncomputable def faults (L : List (Box d)) (R q : Nat) (z : Window d) (i : Fin d) :=
  sumI (fun k => sumI (fun l => exceptionCost L R q i k l z))

theorem cubic (L : List (Box d)) (R q : Nat) (t : Ink) (z : Window d)
    (b : Box d) (i : Fin d) :
    height L R q t z b i ^ 3 ≤
      triples (survivor L R q t z b i) + 3*height L R q t z b i * faults L R q z i := by
  have a := triple_mono (three_terms L R q t z b i)
  simp only [triple_add] at a
  simp only [triples,sumI_mul,axis_mul] at a
  unfold height faults
  simp only [triples]
  grind

end Ternary.AsphodelCost
