import Ternary.ReedwarblerDifferent

/-! No charge for relaying between silent endpoints on the same row. -/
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

theorem linked (m : samePair (axis b i) (axis c i)=1) (x : Window d) :
    visibly i b c x=lit x b c := by
  unfold visibly
  split
  · rename_i g
    apply Eq.symm
    by_cases v : Mark b c x
    · cases d with
      | zero => exact Fin.elim0 i
      | succ d =>
        obtain ⟨y,e⟩ := Treecreeper.peel x i
        rw [g] at e
        subst x
        have z := ((selected i y none b c).mp v).1
        have no (s t : Side) (q : samePair s t=1) : ¬ On s t none := by
          revert q
          cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide +kernel
        exact False.elim (no _ _ m z)
    unfold Mark lit at v
    unfold lit
    omega
  rfl

theorem crossing_table (m : samePair s t=1) (p q : Nat)
    (a : p=0 ∨ p=1) (z : q=0 ∨ q=1) :
    disparity s t p q=(if p=q then 0 else 1) := by
  have v := charge_table s t p q a z
  obtain ⟨_,u,w⟩ := common_only m
  rw [m,u,w] at v
  rcases a with rfl|rfl <;> rcases z with rfl|rfl <;> simp_all

theorem cost_common (u : b∈L) (v : c∈L) (x : Window d)
    (m : samePair (axis b i) (axis c i)=1) :
    toll (relay L) i x b c =
      uses L i x b c*incomingAt x b c + uses L i x c b*incomingAt x c b := by
  have n := (same_side (axis c i) (axis b i)).trans m
  rw [Mangotree.amount,crossing_table m _ _ (binary ..) (binary ..),linked m,state,state]
  unfold uses incomingAt endMark
  rw [litSwap x c b]
  have z : lit x b c=0 ∨ lit x b c=1 := by unfold lit;omega
  rcases z with z|z
  · simp [z]
  have w : oddHit x b=0 ∨ oddHit x b=1 := by unfold oddHit;omega
  have g : oddHit x c=0 ∨ oddHit x c=1 := by unfold oddHit;omega
  have h := propagate u v m z
  have a : Open L i x b → oddHit x b=0 := clear
  have e : Open L i x c → oddHit x c=0 := clear
  simp only [n,m,z,Nat.mul_one,true_and]
  grind

end Ternary.Reedwarbler
