import Ternary.GreenletDeposit

/-! Retain every half-unit saved in the previous global bound. -/
namespace Ternary.Greenlet
open Lower Chart
set_option maxHeartbeats 4030000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem transfer (h : CometCore.Twice L) :
    6*census 1 1 (ind (Thin L)) ≤ census 1 1 (due L) := by
  let F (x : Window d) := duos L (fun a b => ind (Target L a b) x)
  have f (x : Window d) : 3*ind (Thin L) x≤F x := by
    by_cases v : Thin L x
    · have r (a b : Box d) : ind (Target L a b) x=lit x a b := by
        rw [← show ind (Mark a b) x=lit x a b from congrFun (ind_mark ..) x]
        simp [ind,Target,v]
      simp only [F,r]
      simp [ind,v,v.2]
    simp [ind,v]
  have t := census_mono 1 1 f
  unfold F at t
  rw [census_mul,allPairs (fun x a b => ind (Target L a b) x)] at t
  change 3*census 1 1 (ind (Thin L)) ≤ duos L (fun a b => census 1 1 (ind (Target L a b))) at t
  have z := duo_le (L:=L) (fun _ u _ v => deposit h u v)
  rw [twice] at z
  unfold due
  rw [allPairs (fee L)]
  omega

noncomputable def surplus (L : List (Box d)) (x : Window d) : Nat :=
  2*Gyrfalcon.cost L x-due L x

theorem rebate (h : Double L) :
    21*4^d+2*census 1 1 (ind (Five L))+3*DawnCut.excess L+12*DawnCut.pairsSaved L+
      census 1 1 (surplus L) ≤ 2^d*(5*CometInd.edges L+9*L.length) := by
  have t := census_mono 1 1 (Berrypecker.local_bound h)
  simp only [census_const,census_add,census_mul,liveCount,census_count] at t
  rw [show 1+3*1=4 by decide] at t
  have r (x) : surplus L x+due L x=2*Gyrfalcon.cost L x :=
    Nat.sub_add_cancel (old_bound (Sandgrouse.partial_of_full h) x)
  have w := congrArg (census 1 1) (funext r)
  rw [census_add,census_mul] at w
  have := transfer (Sandgrouse.partial_of_full h)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 5,Nat.mul_left_comm (2^d) 9]
  unfold DawnCut.excess DawnCut.pairsSaved
  omega

end Ternary.Greenlet
