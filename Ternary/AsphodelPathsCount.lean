import Ternary.AsphodelPathsValue

/-! Sum over actual retained degrees rather than a uniform cap. -/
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
theorem survivors (h : Double L) (R q : Nat) (t : Ink) (z : Window d) (b : Box d) :
    sumI (fun i => triples (survivor L R q t z b i)) ≤ 6*q*(loadR L R z)^3 := by
  let F : Quad d := fun k i l m => survivor L R q t z b i k l m
  change quads (fun i k l m => F k i l m) ≤ _
  rw [swap_rows F,last_row]
  have a (k l m : Fin d) : sumI (fun i => F k i l m) ≤
      slot L R z k * slot L R z l * slot L R z m * (6*q) := by
    simp only [F,survivor,sumI_mul]
    exact Nat.mul_le_mul_left _ (width h R q t z b k l m)
  apply Nat.le_trans (triple_mono a)
  simp only [triples,axis_mul,sumI_mul,loadR]
  grind

end Ternary.AsphodelPaths
