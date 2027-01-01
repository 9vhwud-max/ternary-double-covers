import Ternary.AsphodelTrace3Bins

/-! The number of pairs with the same colour. -/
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
noncomputable def joint (L : List (Box d)) (R : Nat) (v : Window d) : Triple d :=
  fun i j k => slot L R v k *
    (if colour L v i k=colour L v j k then slot L R v i * slot L R v j else 0)

theorem sum_cells (L : List (Box d)) (R : Nat) (v : Window d) (k : Fin d) :
    sumI (fun i => sumI (fun j => joint L R v i j k)) =
      slot L R v k * ((sumI (cell L R v k false))^2+(sumI (cell L R v k true))^2) := by
  have a (i j : Fin d) : joint L R v i j k = slot L R v k *
      (cell L R v k false i*cell L R v k false j+cell L R v k true i*cell L R v k true j) := by
    unfold cell joint
    cases colour L v i k <;> cases colour L v j k <;> simp
  simp only [a,sumI_mul,sumI_add,axis_mul,Nat.pow_two]

end Ternary.AsphodelTrace3
