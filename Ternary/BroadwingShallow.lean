import Ternary.BroadwingLift

/-! A criterion depending on the splitting depth, not the ambient dimension. -/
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
def Shallow (L : List (Box d)) (k : Nat) :=
  ∀ b∈L, ∀ c∈L, b≠c → live b c → Saltator.depth b c≤k+1

theorem absorbed (u : b∈L) (v : c∈L) (a : Shallow L k) :
    spill k b c=0 := by
  have t (x : Window d) : over k x b c=0 := by
    by_cases h : lit x b c=0
    · simp [over,h]
    have m : lit x b c=1 := by unfold lit at *;omega
    unfold over
    split
    · rename_i r
      have n : b≠c := by
        intro z
        subst c
        rw [lit,loop] at m
        exact absurd (r.symm.trans m) (by decide)
      have e : live b c := Classical.byContradiction fun p => h (vanished p x)
      have := a b u c v n e
      have := one_lost (b:=b) (c:=c) (x:=x) m
      rw [show exposed x b c-k=0 by omega,Nat.zero_mul]
    rfl
  simp [spill,t,census_const]

theorem zero (a : Shallow L k) : overflow L k=0 := by
  have q (A : List (Box d)) : duos A (fun _ _ => 0)=0 := by
    induction A with
    | nil => rfl
    | cons b B ih => simp only [duos,total_const,Nat.zero_mul,ih,Nat.zero_add]
  refine Eq.trans (Sittella.pairs_eq ?_) (q L)
  intro b u c v
  rw [absorbed u v a,absorbed v u a,Nat.zero_add]

theorem degree (h : Double L) (a : Shallow L k)
    (u : (1+8*k)*CometInd.edges L≤(4+20*k)*L.length) :
    2^d≤L.length := by
  apply criterion h k
  rw [zero a,Nat.mul_zero,Nat.add_zero]
  exact Nat.mul_le_mul_left _ u

end Ternary.Broadwing
