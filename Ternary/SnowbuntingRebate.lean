import Ternary.HeronbillConnected

/-! Keep every unspent half unit on the nonempty rows. -/
namespace Ternary.Snowbunting
open Lower Chart
set_option maxHeartbeats 4430000
set_option maxRecDepth 4436

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Emeraldtoucan Firetail Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
open Flowerpiercer Scaup
noncomputable def rebate (L : List (Box d)) (x : Window d) (a b : Box d) :=
  if Active.count L x=0 then 0 else 2*lit x a b-Greenlet.fee L x a b

noncomputable def discount (L : List (Box d)) (x : Window d) :=
  duos L (rebate L x)

noncomputable def saving (L : List (Box d)) (a b : Box d) :=
  census 1 1 (fun x => rebate L x a b)

theorem marked (h : Double L) (v : Active.count L x≠0) :
    Greenlet.due L x+discount L x=2*duos L (lit x) := by
  rw [Greenlet.due,discount,←Crestedlark.add,←Greenlet.twice]
  apply Sittella.pairs_eq
  intro b u c w
  have t := Greenlet.dominated (Sandgrouse.partial_of_full h) u w x
  have := Berrypecker.bound_entry L x b c
  rw [rebate,ite_eq_right v]
  omega

theorem empty (v : Active.count L x=0) : discount L x=0 := by
  have t (A : List (Box d)) : duos A (rebate L x)=0 := by
    induction A with
    | nil => rfl
    | cons b A ih =>
      have z : rebate L x b=fun _ => 0 := by funext c;simp [rebate,v]
      rw [duos,ih,z,total_const,Nat.zero_mul,Nat.zero_add]
  exact t _

theorem sum (L : List (Box d)) :
    census 1 1 (discount L)=duos L (saving L) := by
  unfold discount saving
  rw [allPairs (rebate L)]

end Ternary.Snowbunting
