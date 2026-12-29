import Ternary.SaltatorCounts

/-! Include nonedges in both equalities by zero extension. -/
namespace Ternary.Saltator
open Lower Chart
set_option maxHeartbeats 3870000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat Scaup Stoneturner
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem null_end (p : ¬live b c) : headcount b c=0 := by
  simp [headcount,endMark,vanished p,census_const]

theorem null_joint (p : ¬live b c) : joined b c=0 := by
  have := paired b c
  rw [null_end p] at this
  omega

theorem null_N2 (p : ¬live b c) : N2 b c=0 := by
  have t : inter b c=fun _ => 0 :=
    funext (fun z => Classical.byContradiction (fun u => p ⟨z,u⟩))
  have a (x : Window d) : trace x b c=0 := by
    rw [trace,t]
    simpa using mass_mul x 0 (fun _ => 1)
  simp [N2,matched,a,census_const]

theorem incident_eq (b c : Box d) :
    2^depth b c*headcount b c=2^d*adj b c := by
  by_cases p : live b c
  · simp [first_bill p,adj,p]
  simp [null_end p,adj,p]

theorem refund_eq (b c : Box d) : 2*N2 b c=common b c*joined b c := by
  by_cases p : live b c
  · exact same_bill p
  simp [null_joint p,null_N2 p]

end Ternary.Saltator
