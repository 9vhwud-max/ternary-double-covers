import Ternary.MillbirdClass

/-! The seventy-unit cut bound for arbitrary partial support. -/
namespace Ternary.Needletail
open Lower Chart
set_option maxHeartbeats 4670000
set_option maxRecDepth 4676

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
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Millbird
theorem inflow (h : CometCore.Twice L) :
    2^d*(11*L.length) ≤
      2^d*(L.length+2*CometInd.edges L+exemptions 11 L)+70*duos L uneven := by
  have a := Nat.mul_le_mul_left (2^d) (owe 11 L)
  rw [Nat.mul_add,Nat.mul_add] at a
  have s := Millbird.class_bound h
  rw [←edge_sum,Nat.mul_add,Nat.mul_add]
  omega

theorem allowance (h : CometCore.Twice L) :
    630*CometCore.weight L+70*Greenthroat.residual L ≤
      2^d*(270*L.length+142*CometInd.edges L+exemptions 11 L) := by
  have := inflow h
  have := Greenthroat.actual h
  grind

theorem open_support (h : CometCore.Twice L) (u : AllOpen L) :
    630*CometCore.weight L+70*Greenthroat.residual L ≤
      2^d*(270*L.length+142*CometInd.edges L) := by
  have g := allowance h
  rwa [Heronbill.clear u,Nat.add_zero] at g

theorem open_degree (h : CometCore.Twice L) (u : AllOpen L)
    (s : 71*CometInd.edges L≤180*L.length) :
    CometCore.weight L≤2^d*L.length := by
  have t := open_support h u
  have := Nat.mul_le_mul_left (2^d) s
  grind

end Ternary.Needletail
