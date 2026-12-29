import Ternary.PipipiMixed

/-! Disconnected graphs at average degree 86/17 with a numerical allowance. -/
namespace Ternary.Pipipi
open Lower Chart
set_option maxHeartbeats 4550000
set_option maxRecDepth 4556

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
theorem few (h : DawnMix.Mixed A M)
    (a : 17*CometInd.edges A≤43*A.length) (s : closed Pinefinch.tri A≤94) :
    2^d≤A.length+M.length := by
  have := clean h
  omega

theorem numerous (h : DawnMix.Mixed A M) (a : 17*CometInd.edges A≤43*A.length)
    (u : A.length+M.length+k≤2^d) :
    378*k+7*closed (fun _ => 1) A≤11*closed Pinefinch.tri A := by
  have := shortage h u
  have := Quailthrush.at_least A
  omega

theorem balanced (h : DawnMix.Mixed A M) (a : 17*CometInd.edges A≤43*A.length)
    (v : 11*closed Pinefinch.tri A≤7*closed (fun _ => 1) A+377) :
    2^d≤A.length+M.length := by
  apply Classical.byContradiction
  intro n
  have := numerous (k:=1) h a (by omega)
  omega

theorem triangle_free (h : DawnMix.Mixed A M) (a : 17*CometInd.edges A≤43*A.length)
    (v : NoThree A) : 2^d≤A.length+M.length :=
  few h a (by rw [(three_iff A).mpr v];decide)

theorem full (h : Double A) (a : 17*CometInd.edges A≤43*A.length)
    (s : closed Pinefinch.tri A≤94) : 2^d≤A.length := by
  have v : DawnMix.Mixed A [] := fun p => by rw [h p];rfl
  exact few v a s

end Ternary.Pipipi
