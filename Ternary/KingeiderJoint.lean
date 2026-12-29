import Ternary.WoodcreeperImbalance

/-! Interpolate the two independent mask cancellations with no loss. -/
namespace Ternary.Kingeider
open Lower Chart
set_option maxHeartbeats 4470000
set_option maxRecDepth 4476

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
theorem credit (h : DawnMix.Mixed A M) :
    9*4^d+duos A uneven+2*DawnCut.pairsSaved (copies A M)+
      census 1 1 (Flowerpiercer.surplus (copies A M)) ≤
      2^d*(2*CometInd.edges A+4*A.length+9*M.length) := by
  have a := cover h
  have f : AtMost (copies A M) := fun p => Nat.le_of_eq (a p)
  have g := Snowbunting.global a
  have q := Skuabird.reserve A M
  unfold Bank at q
  rw [Skuabird.length,Skuabird.edge_sum f] at g
  rw [Woodcreeper.imbalance h]
  grind

theorem interpolate (h : DawnMix.Mixed A M) (l : Limited A k) :
    (12+18*k)*4^d+4*k*DawnCut.pairsSaved (copies A M)+
        2*k*census 1 1 (Flowerpiercer.surplus (copies A M)) ≤
      2^d*((8+8*k)*A.length+(1+4*k)*CometInd.edges A+(12+18*k)*M.length) := by
  have a := Woodcreeper.charges h
  have q := sum_limit l
  have g := Nat.mul_le_mul_left (2*k) (Kingeider.credit h)
  grind

end Ternary.Kingeider
