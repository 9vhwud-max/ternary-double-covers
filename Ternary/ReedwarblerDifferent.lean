import Ternary.ReedwarblerOpen

/-! The row-dependent choice never increases the quote at a split. -/
namespace Ternary.Reedwarbler
open Lower Chart
set_option maxHeartbeats 4210000
set_option maxRecDepth 4216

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

theorem distinct (i : Fin d) (b : Box d) (v : c∈L)
    (m : samePair (axis b i) (axis c i)=0) (x : Window d) :
    isPair (axis b i)*gate (relay L) i x b*visibly i b c x =
      splits i b c*endMark x b c := by
  have t : isPair (axis b i)=0 ∨ isPair (axis b i)=1 := by
    cases axis b i <;> simp [isPair]
  have e : splits i b c=isPair (axis b i) := by simp [splits,Stoneturner.drop,m]
  rcases t with t|t
  · simp [e,t]
  have k := e.trans t
  rw [t,k,←keep_end t,Nat.one_mul,Nat.one_mul,state]
  rcases seeing i b c x with r|r
  · simp [r]
  have a : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  rcases a with a|a
  · simp [a,Open.exit (L:=L) v a k r]
  have g : ¬Open L i x b := fun u => by have := clear u;omega
  simp [g,a]

theorem visible_rev (i : Fin d) (b c : Box d) (x : Window d) :
    visibly i b c x=visibly i c b x := by rw [visibly,visibly,litSwap]

theorem cost_distinct (u : b∈L) (v : c∈L) (x : Window d)
    (m : samePair (axis b i) (axis c i)=0) :
    toll (relay L) i x b c=splits i b c*endMark x b c+splits i c b*endMark x c b := by
  have w := charge_table (axis b i) (axis c i) _ _
    (binary (relay L) i x b) (binary (relay L) i x c)
  rw [m,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] at w
  rw [Mangotree.amount,w,Nat.add_mul,distinct i b v m,visible_rev,distinct i c u ((same_side _ _).trans m)]

end Ternary.Reedwarbler
