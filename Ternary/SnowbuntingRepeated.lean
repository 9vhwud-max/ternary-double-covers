import Ternary.SnowbuntingGlobal

/-! An edge without any possible triangle apex is free, in particular a repeated pair. -/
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
def Untargeted (L : List (Box d)) (a b : Box d) :=
  ∀ y p, ¬Apex L a b p y

theorem waived (m : Untargeted L a b) (x : Window d) :
    Greenlet.fee L x a b=0 := by
  have z (p) : ¬Hint L x a b p := by
    rintro ⟨y,_,_,e⟩
    exact m y p e
  apply Greenlet.waived
  · exact fun p j => False.elim (z p j)
  rintro ⟨p,_,u,_⟩
  exact z p u

theorem ends (m : Untargeted L a b) (i : a∈L) :
    2*headcount a b ≤ saving L a b := by
  rw [headcount,saving,←census_mul]
  apply census_mono
  intro x
  have g : oddHit x a≤Active.count L x := member _ i
  rw [rebate,waived m,endMark]
  split
  · have u : oddHit x a=0 := by omega
    simp [u]
  have z : oddHit x a≤1 := by unfold oddHit;omega
  have := Nat.mul_le_mul_right (lit x a b) z
  omega

theorem loop_free (L : List (Box d)) (a : Box d) : Untargeted L a a := by
  intro y p h
  exact h.2.2.2.1 rfl

theorem repeated (u : a∈L) : 2*2^d ≤ saving L a a := by
  have t := Snowbunting.ends (loop_free L a) u
  have m : headcount a a=2^d := by simp only [headcount,on_self,odd_count]
  rwa [m] at t

end Ternary.Snowbunting
