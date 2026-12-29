import Ternary.CoppersmithEnds

/-! Pay only the exposed overflow above a fixed threshold. -/
namespace Ternary.Broadwing
open Lower Chart
set_option maxHeartbeats 4230000
set_option maxRecDepth 4236

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith

/-- Exposed splits above a cap, even on rows with no marked vertex. -/
def over (k : Nat) (x : Window d) (b c : Box d) :=
  if oddHit x b=0 then (exposed x b c-k)*lit x b c else 0

def incidence (x : Window d) (b c : Box d) := Saltator.depth b c*endMark x b c

theorem single (k : Nat) (n : Active.count L x≠0) (b c : Box d) :
    exposed x b c*lit x b c ≤
      incidence x b c+over k x b c+k*spareEnd L x b c := by
  have t : lit x b c=0 ∨ lit x b c=1 := by unfold lit;omega
  rcases t with t|t
  · rw [t,Nat.mul_zero]
    omega
  have m := one_lost (b:=b) (c:=c) (x:=x) t
  have r : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases r with r|r <;> simp [incidence,over,spareEnd,endMark,n,r,t] <;> omega

theorem edge (L : List (Box d)) (k : Nat) (x : Window d) (b c : Box d) :
    exposedFee L x b c ≤
      (incidence x b c + incidence x c b) +
      (over k x b c + over k x c b) +
      k*(spareEnd L x b c+spareEnd L x c b) := by
  unfold exposedFee
  split
  · exact Nat.zero_le _
  rename_i n
  have u := single k n b c
  have v := single k n c b
  rw [litSwap x c b] at v
  rw [Nat.add_mul,Nat.mul_add]
  omega

theorem row (h : Double L) (k : Nat) (x : Window d) :
    Coppersmith.fee L x ≤
      duos L (fun b c => incidence x b c + incidence x c b) +
      duos L (fun b c => over k x b c + over k x c b) + k*spare L x := by
  have q := Pinkfoot.duo_le (L:=L) (fun b _ c _ => edge L k x b c)
  rw [Crestedlark.add,Crestedlark.add,Mangotree.scale,row_spare h] at q
  exact q

end Ternary.Broadwing
