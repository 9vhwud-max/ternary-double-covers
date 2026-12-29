import Ternary.QuailthrushClosed

/-! Add up the open and closed prices, including their common-window saving. -/
namespace Ternary.Quailthrush
open Lower Chart
set_option maxHeartbeats 4540000
set_option maxRecDepth 4546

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
theorem compensated (h : CometCore.Twice L) (s : Ploverling.Split L A B)
    (u : AllOpen A) (v : Booby.Pure B) :
    756*CometCore.weight L+1512*Ploverling.overlapCost A B+84*Greenthroat.residual A+
        2^d*closed Pinefinch.saving L ≤
      2^d*(326*L.length+170*CometInd.edges L+8*closed Pinefinch.tri L) := by
  have w := Greenthroat.open_support (s.left h) u
  have z := Pinefinch.pure (s.rev.left h) v
  have t := s.account h
  rw [s.size,s.edges,at_split s u v,at_split s u v]
  grind

theorem components (h : CometCore.Twice L) :
    756*CometCore.weight L+2^d*closed Pinefinch.saving L ≤
      2^d*(326*L.length+170*CometInd.edges L+8*closed Pinefinch.tri L) := by
  obtain ⟨A,B,s,u,v⟩ := Ploverling.by_status L
  have := compensated h s u v
  omega

theorem degree (h : CometCore.Twice L)
    (v : 170*CometInd.edges L+8*closed Pinefinch.tri L≤430*L.length+closed Pinefinch.saving L) :
    CometCore.weight L≤2^d*L.length := by
  have t := components h
  have := Nat.mul_le_mul_left (2^d) v
  grind

end Ternary.Quailthrush
