import Ternary.PloverlingSeparate

/-! Disjoint physical supports have an exact parity overlap debit. -/
namespace Ternary.Ploverling
open Lower Chart
set_option maxHeartbeats 4510000
set_option maxRecDepth 4516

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
theorem Apart.add_edges (g : Apart A B) :
    CometInd.edges (A++B)=CometInd.edges A+CometInd.edges B := by
  induction A with
  | nil => simp [CometInd.edges,duos]
  | cons b A ih =>
    have t : Apart A B := fun c v => g c (List.mem_cons_of_mem _ v)
    have z (c) (u : c∈B) : adj b c=0 := by
      simp [adj,g b (List.mem_cons_self ..) c u]
    have w : total B (adj b)=0 := by rw [Sittella.sum_eq z,total_const,Nat.zero_mul]
    unfold CometInd.edges at *
    have := ih t
    simp only [List.cons_append,duos,plus,w]
    omega

theorem Split.edges (g : Split L A B) :
    CometInd.edges L=CometInd.edges A+CometInd.edges B :=
  (Sittella.pairs_perm g.perm adj Turnstone.reverse_adj).trans g.sep.add_edges

def overlapCost (A B : List (Box d)) :=
  census 1 1 fun x => CometCore.bit A x*CometCore.bit B x

theorem Split.parity (g : Split L A B) (h : CometCore.Twice L) (x : Window d) :
    CometCore.bit L x+2*(CometCore.bit A x*CometCore.bit B x)=
    CometCore.bit A x+CometCore.bit B x := by
  have e := g.sum (vol x)
  have u := CometCore.even (g.left h) x
  have v := CometCore.even (g.rev.left h) x
  rcases (show CometCore.bit A x=0 ∨ CometCore.bit A x=1 by unfold CometCore.bit;omega)
    with a|a <;> rw [a] <;> unfold CometCore.bit at * <;> omega

theorem Split.account (g : Split L A B) (h : CometCore.Twice L) :
    CometCore.weight L+2*overlapCost A B=CometCore.weight A+CometCore.weight B := by
  have r := congrArg (census 1 1) (funext (g.parity h))
  rw [census_add,census_mul,census_add] at r
  exact r

end Ternary.Ploverling
