import Ternary.ShortwingLetters

/-! A signed adjacency operator, with skipped axes. -/
namespace Ternary.Shortwing
open Lower Chart
set_option maxHeartbeats 3740000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
def run : {n : Nat} → Window n → (Window n → Int) → Window n → Int
  | 0, _, _, _ => 0
  | _+1, (none,p), f, (u,y) => run p (fun z => f (u,z)) y
  | _+1, (some i,p), f, (u,y) => f (perm i u,y) + sign i u * run p (fun z => f (u,z)) y

def width : {n : Nat} → Window n → Int
  | 0,_ => 0
  | _+1,(none,p) => width p
  | _+1,(some _,p) => 1+width p

theorem linear_run (q : Window d) : MapZ (run q) := by
  intro a b f g x
  induction d with
  | zero => simp [run]
  | succ d ih =>
    obtain ⟨_|i,p⟩ := q
    · exact ih _ _ _ _
    obtain ⟨u,y⟩ := x
    simp only [run,ih p (fun z => f (u,z)) (fun z => g (u,z))]
    grind

theorem on_zero (q : Window d) (x : Window d) : run q (fun _ => 0) x=0 := by
  simpa using linear_run q 0 0 (fun _ => 0) (fun _ => 0) x

end Ternary.Shortwing
