import Ternary.ShortwingRun

/-! The signed adjacency operator squares to its active dimension. -/
namespace Ternary.Shortwing
open Lower Chart
set_option maxHeartbeats 3740000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
theorem twice (q : Window d) (f : Window d → Int) (x : Window d) :
    run q (run q f) x=width q*f x := by
  induction d with
  | zero => simp [run,width]
  | succ d ih =>
    obtain ⟨u,y⟩ := x
    obtain ⟨_|i,p⟩ := q
    · exact ih p (fun z => f (u,z)) y
    have t : run p (fun z => run (n:=d+1) (some i,p) f (u,z)) y =
        run p (fun z => f (perm i u,z)) y+sign i u*(width p*f (u,y)) := by
      simpa only [run,Int.one_mul,ih] using
        linear_run p 1 (sign i u) (fun z => f (perm i u,z)) (run p (fun z => f (u,z))) y
    rw [run,t,run,change_sign,invol,width]
    have := sign_sq i u
    grind

end Ternary.Shortwing
