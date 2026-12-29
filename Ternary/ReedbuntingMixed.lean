import Ternary.ReedbuntingExempt

/-! The exemption criterion with no loss per mask. -/
namespace Ternary.Reedbunting
open Lower Chart
set_option maxHeartbeats 4450000
set_option maxRecDepth 4456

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
open Skuabird
theorem mixed (h : DawnMix.Mixed A M) :
    756*2^d ≤ 326*A.length+170*CometInd.edges A+exemptions 11 A+756*M.length := by
  have a := cover h
  have t := Skuabird.criterion a (reserve A M)
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (a p)
  rw [Skuabird.length,Skuabird.edge_sum f] at t
  have := charges A M 11
  omega

theorem enough (h : DawnMix.Mixed A M)
    (u : 170*CometInd.edges A+exemptions 11 A≤430*A.length) :
    2^d≤A.length+M.length := by
  have := mixed h
  omega

theorem opened (h : DawnMix.Mixed A M) (g : AllOpen A)
    (u : 17*CometInd.edges A≤43*A.length) : 2^d≤A.length+M.length := by
  apply enough h
  rw [Heronbill.clear g]
  omega

theorem shortage (h : DawnMix.Mixed A M) (u : A.length+M.length+k≤2^d) :
    430*A.length+756*k ≤ 170*CometInd.edges A+exemptions 11 A := by
  have := mixed h
  omega

end Ternary.Reedbunting
