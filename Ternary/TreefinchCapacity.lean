import Ternary.TreefinchCopy

/-! A single incoming external box uses at most one unit of capacity across the key. -/
namespace Ternary.Treefinch
open Lower Chart
set_option maxHeartbeats 4640000
set_option maxRecDepth 4646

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
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
theorem residual (h : CometCore.Twice L) (t : L.Perm (c::B))
    (e : Inside b c) (x : Window d) :
    total B (endMark x b)≤oddHit x b := by
  have v := Sandgrouse.row_le h x b
  rw [total_perm t,total_cons,trace_inside e] at v
  have y : total B (lit x b)≤total B (trace x b) :=
    total_le B _ _ fun a _ => Nat.mod_le _ _
  unfold endMark
  rw [total_scale]
  rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with u|u
  · simp [u]
  rw [Sandgrouse.singleton_trace u] at v
  rw [u,Nat.one_mul]
  omega

/-- The projection need not itself occur in the list. -/
theorem residual_sum (h : CometCore.Twice L) (t : L.Perm (c::B))
    (e : Inside b c) : total B (headcount b)≤2^d := by
  have a : census 1 1 (fun x => total B (endMark x b))≤
      census 1 1 (fun x => oddHit x b) := by
    apply census_mono
    exact residual h t e
  rw [census_total 1 1 B (fun x a => endMark x b a),odd_count] at a
  exact a

/-- The total fraction cut out of the class by this one box is at most one. -/
theorem capacity (h : CometCore.Twice L) (m : c∈L)
    (v : live b c) (w : ¬StepOut b c) (j : key b≠key c) :
    total L (fun a => memberOf b a*headcount a c)≤2^d := by
  have t := List.perm_cons_erase m
  have r := residual_sum h t (projection v w).2.1
  rw [total_perm t,total_cons,memberOf,ite_eq_right j,Nat.zero_mul,Nat.zero_add]
  apply Nat.le_trans _ r
  apply total_le
  intro a _
  by_cases x : key b=key a
  · simp [memberOf,x,(hits_class v w x).2]
  simp [memberOf,x]

end Ternary.Treefinch
