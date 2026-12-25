import Ternary.ShrikeTwin

/-! Moving a single transverse letter exposes a neighbour of a positive window. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
/-- Only letter-to-letter neighbours are charged. -/
def near (L : List (Box d)) (p : Window d) (j : Fin d) :=
  if axis p j = none then 0 else
    sum3 (fun x => (units L (child p j x)).length) - (units L p).length

def border (L : List (Box d)) (p : Window d) := sumI (near L p)

theorem near_charge (P Q : Nat) (L : List (Box d)) (j : Fin d) :
    census P Q (fun p => near L p j) ≤ 2*census P Q (fun p => (units L p).length) := by
  rw [←census_mul]
  apply grouped P Q j
  · intro c hc; simp [near,hc]
  · intro c _
    simp only [near,sum3,axis_put_self,Option.some_ne_none,ite_false,child,put_twice]
    omega

private theorem all_const (d a : Nat) : sumI (fun _ : Fin d => a) = d*a := by
  induction d with
  | zero => simp [sumI]
  | succ d ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

theorem border_charge (P Q : Nat) (L : List (Box d)) :
    census P Q (border L) ≤ 2*d*census P Q (fun p => (units L p).length) := by
  have he := sumI_mono (near_charge P Q L)
  rw [←census_sumI P Q (fun j p => near L p j),all_const] at he
  unfold border
  grind

end Ternary.Shrike
