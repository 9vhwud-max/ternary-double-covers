import Ternary.PipipiMasks

/-! Combine compensation and the exact mask cancellation in any dimension. -/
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
theorem mixed (h : DawnMix.Mixed A M) :
    2^d*(756*2^d+closed Pinefinch.saving A)+1512*maskPairs M ≤
      2^d*(326*A.length+170*CometInd.edges A+8*closed Pinefinch.tri A+756*M.length) := by
  have := account h
  have := components (ordinary h)
  grind

theorem clean (h : DawnMix.Mixed A M) :
    756*2^d+closed Pinefinch.saving A ≤
      326*A.length+170*CometInd.edges A+8*closed Pinefinch.tri A+756*M.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  have := mixed h
  omega

theorem sufficient (h : DawnMix.Mixed A M)
    (u : 170*CometInd.edges A+8*closed Pinefinch.tri A≤430*A.length+closed Pinefinch.saving A) :
    2^d≤A.length+M.length := by
  have := clean h
  omega

theorem shortage (h : DawnMix.Mixed A M) (u : A.length+M.length+k≤2^d) :
    430*A.length+756*k+closed Pinefinch.saving A ≤
      170*CometInd.edges A+8*closed Pinefinch.tri A := by
  have := clean h
  omega

end Ternary.Pipipi
