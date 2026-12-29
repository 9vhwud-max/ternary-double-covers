import Ternary.FlowerpiercerSeven

/-! Combine the three-, five- and seven-window prices while retaining large-row savings. -/
namespace Ternary.Flowerpiercer
open Lower Chart
set_option maxHeartbeats 4150000
set_option maxRecDepth 4156

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
def surplus (L : List (Box d)) (x : Window d) :=
  duos L (lit x)+4*count L x-(9+DawnCut.boundary L x+4*DawnCut.refund L x)

theorem local_bound (h : Double L) (x : Window d) :
    18+Greenlet.due L x+2*DawnCut.boundary L x+8*DawnCut.refund L x+
      2*surplus L x ≤ 4*duos L (lit x)+8*count L x+6*ind (Thin L) x := by
  have := DawnCut.localMarks h x
  have := DawnCut.localEdges h x
  have := DawnCut.single L x
  have := DawnCut.evenBoundary L x
  have := oddGraph h x
  have := Greenlet.any (Sandgrouse.partial_of_full h) x
  have v3 : Thin L x → Greenlet.due L x=0 := Greenlet.at_three (Sandgrouse.partial_of_full h)
  have v5 : Five L x → Greenlet.due L x≤2 := Greenlet.at_five (Sandgrouse.partial_of_full h)
  have v7 : Seven L x → Greenlet.due L x≤10 := seven (Sandgrouse.partial_of_full h)
  unfold surplus ind
  unfold Treetop.Five at v5
  unfold Seven at v7
  unfold Thin at v3 ⊢
  split <;> omega

theorem global_bound (h : Double L) :
    9*4^d+DawnCut.excess L+4*DawnCut.pairsSaved L+census 1 1 (surplus L) ≤
      2^d*(2*CometInd.edges L+4*L.length) := by
  have w := census_mono 1 1 (local_bound h)
  simp only [census_const,census_add,census_mul,liveCount,census_count] at w
  rw [show 1+3*1=4 by decide] at w
  have := Greenlet.transfer (Sandgrouse.partial_of_full h)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 4]
  unfold DawnCut.excess DawnCut.pairsSaved
  omega

end Ternary.Flowerpiercer
