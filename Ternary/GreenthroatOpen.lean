import Ternary.BoobyPure

/-! The open-class criterion on arbitrary physical support. -/
namespace Ternary.Greenthroat
open Lower Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 4506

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
open Sandgrouse
def residual (L : List (Box d)) :=
  2*DawnCut.pairsSaved L+census 1 1 (Sandgrouse.reserve L)

theorem actual (h : CometCore.Twice L) :
    9*CometCore.weight L+duos L uneven+residual L ≤
      2^d*(2*CometInd.edges L+4*L.length) := by
  have t := Sandgrouse.support h
  rw [arrivals_total h]
  unfold residual
  omega

theorem general (h : CometCore.Twice L) {r : Nat} (t : Redshank.Fits (tariff r) k) :
    27*k*CometCore.weight L+2^d*(r*L.length)+3*k*residual L ≤
      2^d*((1+12*k)*L.length+(1+3*k)*(2*CometInd.edges L)+exemptions r L) := by
  have a := Heronbill.ceiling h t
  have s := Nat.mul_le_mul_left (3*k) (actual h)
  have z := Nat.mul_le_mul_left k (leakage L)
  grind

theorem closed_allowance (h : CometCore.Twice L) :
    756*CometCore.weight L+84*residual L≤
      2^d*(326*L.length+170*CometInd.edges L+exemptions 11 L) := by
  have := general h Heronbill.eleven
  grind

theorem open_support (h : CometCore.Twice L) (v : AllOpen L) :
    756*CometCore.weight L+84*residual L≤2^d*(326*L.length+170*CometInd.edges L) := by
  have t := closed_allowance h
  rwa [Heronbill.clear v,Nat.add_zero] at t

theorem open_degree (h : CometCore.Twice L) (v : AllOpen L)
    (a : 17*CometInd.edges L≤43*L.length) : CometCore.weight L≤2^d*L.length := by
  have t := open_support h v
  have := Nat.mul_le_mul_left (2^d) a
  grind

end Ternary.Greenthroat
