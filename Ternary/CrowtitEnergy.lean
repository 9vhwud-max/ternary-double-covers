import Ternary.CrowtitOne

/-! The total signed energy of a packet vanishes. -/
namespace Ternary.Crowtit
open Lower Chart
set_option maxHeartbeats 3960000
set_option maxRecDepth 4096

open scoped Classical
open Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
noncomputable def work (q : Window d) (f : Window d → Int) (R : Window d → Prop)
    (x : Window d) : Int :=
  let u := run q (mask R f) x
  u*(u-run q f x)

theorem cancellation (q : Window d) (f : Window d → Int) (R : Window d → Prop) :
    value (grid d) (work q f R)=0 := by
  let g := mask R f
  have z : dot (grid d) g (fun x => g x-f x)=0 := by
    apply dot_zero
    intro x
    unfold g mask
    split <;> simp
  have l : run q (fun x => g x-f x)=fun y => run q g y-run q f y := by
    funext y
    simpa only [Int.neg_mul,Int.one_mul,Int.sub_eq_add_neg] using linear_run q 1 (-1) g f y
  have m := orth q _ _ z
  rw [l] at m
  exact m

end Ternary.Crowtit
