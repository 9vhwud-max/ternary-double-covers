import Ternary.QuailthrushSharp
import Ternary.EmberLiftCost

/-! Track all pairs of simultaneous mask marks, not only the first excess. -/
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
theorem ordinary (h : DawnMix.Mixed A M) : CometCore.Twice A :=
  EmberLift.twice h

def maskPairs (M : List (Box d)) := census 1 1 fun x => count M x/2

theorem row (h : DawnMix.Mixed A M) (x : Window d) :
    CometCore.bit A x+count M x=1+2*(count M x/2) := by
  have a (M : List (Box d)) : total (Skuabird.copies A M) (vol x)=
      total A (vol x)+2*total M (vol x) := by
    induction M with
    | nil => simp [Skuabird.copies]
    | cons b M j => rw [Skuabird.copies,total_cons,total_cons,total_cons,j];omega
  have w := double_mod (Skuabird.cover h) x
  rw [a] at w
  have s := totalMod M (vol x)
  change count M x%2=total M (vol x)%2 at s
  unfold CometCore.bit
  omega

theorem account (h : DawnMix.Mixed A M) :
    CometCore.weight A+2^d*M.length=2^d*2^d+2*maskPairs M := by
  have t := congrArg (census 1 1) (funext (row h))
  rw [census_add,census_count,census_add,census_const,Nat.one_mul,census_mul] at t
  rw [←Nat.mul_pow]
  exact t

end Ternary.Pipipi
