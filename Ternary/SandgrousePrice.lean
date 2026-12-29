import Ternary.KingeiderConnected
import Ternary.SandgrouseLedger

/-! An odd-support bound on an arbitrary partial double cover. -/
namespace Ternary.Sandgrouse
open Lower Chart
set_option maxHeartbeats 4480000
set_option maxRecDepth 4486

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
/-- On an even row no fixed base fee is required. -/
def reserve (L : List (Box d)) (x : Window d) :=
  duos L (lit x)+4*count L x-
    (9*CometCore.bit L x+DawnCut.boundary L x+4*DawnCut.refund L x)

theorem row_price (h : CometCore.Twice L) (x : Window d) :
    18*CometCore.bit L x+Greenlet.due L x+2*DawnCut.boundary L x+8*DawnCut.refund L x+
      2*reserve L x ≤ 4*duos L (lit x)+8*count L x+6*ind (Thin L) x := by
  have := vertices_at h x
  have := edges_at h x
  have := CometCore.edgeBit h x
  have := Greenlet.any h x
  unfold reserve
  by_cases e : CometCore.bit L x=0
  · omega
  have := DawnCut.single L x
  have := DawnCut.evenBoundary L x
  have v3 : Thin L x → Greenlet.due L x=0 := Greenlet.at_three h
  have v5 : Five L x → Greenlet.due L x≤2 := Greenlet.at_five h
  have v7 : Seven L x → Greenlet.due L x≤10 := Flowerpiercer.seven h
  unfold Treetop.Five at v5
  unfold Seven at v7
  unfold Thin at v3
  unfold ind Thin
  split <;> omega

theorem support (h : CometCore.Twice L) :
    9*CometCore.weight L+DawnCut.excess L+4*DawnCut.pairsSaved L+census 1 1 (reserve L) ≤
      2^d*(2*CometInd.edges L+4*L.length) := by
  have w := census_mono 1 1 (row_price h)
  simp only [census_add,census_mul,liveCount,census_count] at w
  have := Greenlet.transfer h
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 4]
  unfold CometCore.weight DawnCut.excess DawnCut.pairsSaved
  omega

theorem support_five (h : CometCore.Twice L) (g : 2*CometInd.edges L≤5*L.length) :
    CometCore.weight L≤2^d*L.length := by
  have t := support h
  have u := Nat.mul_le_mul_left (2^d) g
  rw [Nat.mul_add] at t
  simp only [Nat.mul_left_comm (2^d)] at t u
  omega

end Ternary.Sandgrouse
