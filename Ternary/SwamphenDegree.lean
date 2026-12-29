import Ternary.SwamphenGap

/-! An upper bound on the maximum degree implies a bound on all splitting depths. -/
namespace Ternary.Swamphen
open Lower Chart
set_option maxHeartbeats 4240000
set_option maxRecDepth 4246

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
open Broadwing Duskywing
def MaxDegree (L : List (Box d)) (n : Nat) :=
  ∀ (b : Box d) (A : List (Box d)), L.Perm (b::A) → total A (adj b)≤n

theorem partition {A : List (Box d)} (h : CometCore.Twice L) (p : L.Perm (b::A)) :
    total A (headcount b)=2^d := by
  have v := p.mem_iff.mpr (List.mem_cons_self ..)
  have f (x : Window d) : total A (endMark x b)=oddHit x b := by
    have t := end_degree h x v
    rw [total_perm p,total_cons,on_self] at t
    omega
  have e := congrArg (census 1 1) (funext f)
  rw [census_total 1 1 A (fun x c => endMark x b c),odd_count] at e
  exact e

theorem path_bound {A : List (Box d)} (h : Double L) (p : L.Perm (b::c::A))
    (v : live b c) : Saltator.depth b c≤total A (adj b) := by
  have e := partition (Sandgrouse.partial_of_full h) p
  rw [total_cons] at e
  have j := positive_end v
  have t := gap (b:=b) (L:=A) _ (Nat.le_refl _) (by omega)
  rw [←e,Nat.mul_add] at t
  have r : 2^Saltator.depth b c*headcount b c≤2^total A (adj b)*headcount b c := by
    rw [first_bill v]
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_mul_le_mul_right r j)

theorem shallow (h : Double L) (a : MaxDegree L (k+2)) : Shallow L k := by
  intro b u c v e z
  obtain ⟨A,p⟩ := front u v e
  have t := path_bound h p z
  have s := a b (c::A) p
  rw [total_cons,show adj b c=1 by simp [adj,z]] at s
  omega

theorem degree (h : Double L) (a : MaxDegree L (k+2))
    (u : (1+8*k)*CometInd.edges L≤(4+20*k)*L.length) :
    2^d≤L.length := Broadwing.degree h (shallow h a) u

theorem six (h : Double L) (a : MaxDegree L 6)
    (u : 11*CometInd.edges L≤28*L.length) :
    2^d≤L.length := degree (k:=4) h a (by omega)

end Ternary.Swamphen
