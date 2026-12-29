import Ternary.RedshankInternal

/-! In a nonsingleton class every individual outside payment is at most half a unit. -/
namespace Ternary.Redshank
open Lower Chart
set_option maxHeartbeats 4410000
set_option maxRecDepth 4416

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
theorem scarce (h : CometCore.Twice L) (u : b∈L) (v : c∈L)
    (n : key b≠key c) (e : live b c) (z : Saltator.depth b c=0) :
    Pochard.size L b≤1 := by
  obtain ⟨A,p⟩ := front u v (fun g => n (congrArg key g))
  have g := Swamphen.partition h p
  have j := first_bill e
  rw [z,Nat.pow_zero,Nat.one_mul] at j
  rw [total_cons,j] at g
  have t (a) (w : a∈A) : memberOf b a=0 := by
    unfold memberOf
    split
    · next r =>
      have q := member (headcount b) w
      have s := Swamphen.positive_end (clique r)
      omega
    · rfl
  rw [Pochard.size,total_perm p,total_cons,total_cons,Sittella.sum_eq t,
    total_const,Nat.zero_mul]
  simp [memberOf,n]

theorem single_price (b c : Box d) :
    spill b c≤2^d*remote b c := by
  by_cases z : key b=key c
  · simp [spill,z]
  by_cases v : live b c
  · simpa [spill,remote,z,adj,v] using Swamphen.small_end (k:=0) v (by omega)
  simp [spill,z,null_end v]

theorem double_price (h : CometCore.Twice L) (u : b∈L) (v : c∈L) (t : 2≤Pochard.size L b) :
    2*spill b c≤2^d*remote b c := by
  by_cases z : key b=key c
  · simp [spill,z]
  by_cases a : live b c
  · have j : 1≤Saltator.depth b c := by
      by_cases w : Saltator.depth b c=0
      · have := scarce h u v z a w;omega
      omega
    simpa [spill,remote,z,adj,a] using Swamphen.small_end a j
  simp [spill,z,null_end a]

end Ternary.Redshank
