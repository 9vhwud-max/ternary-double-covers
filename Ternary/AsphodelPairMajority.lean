import Ternary.AsphodelTrace3Count

/-! Half of the selected triples use matching colours. -/
namespace Ternary.AsphodelPair
open Cycle Lift
set_option maxHeartbeats 16200000
set_option maxRecDepth 16206

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
theorem selected_triples (L : List (Box d)) (R : Nat) (v : Window d) :
    (loadR L R v)^3≤2*triples (joint L R v) := by
  have a (k : Fin d) :
      slot L R v k*(loadR L R v)^2 ≤ 2*sumI (fun i => sumI (fun j => joint L R v i j k)) := by
    rw [sum_cells,split_degree L R v k]
    have e := sq_amgm (sumI (cell L R v k false)) (sumI (cell L R v k true))
    have u := Nat.mul_le_mul_left (slot L R v k) e
    grind
  have t := sumI_mono a
  rw [axis_mul,sumI_mul] at t
  rw [←roll (joint L R v),Nat.pow_succ,Nat.mul_comm ((loadR L R v)^2)]
  exact t

end Ternary.AsphodelPair
