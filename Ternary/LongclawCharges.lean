import Ternary.LongclawTwo

/-! Express the obstruction at a pair via the two actual degrees. -/
namespace Ternary.Longclaw
open Lower Chart
set_option maxHeartbeats 4600000
set_option maxRecDepth 4606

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
theorem pair_charge (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (t : A.Perm (b::c::B)) :
    A.length+Shorelark.degree A b+Shorelark.degree A c≤
      CometInd.edges A+adj b c+Redbird.cost b c := by
  have v := two_cost h z (reindex s t)
  have e : CometInd.edges A =
      total (c::B) (adj b)+(total B (adj c)+CometInd.edges B) :=
    Sittella.pairs_perm t adj Turnstone.reverse_adj
  have f := (Shorelark.incident t).1
  have g := (Shorelark.incident (t.trans (.swap c b B))).1
  rw [total_cons,Turnstone.reverse_adj c b] at g
  rw [←t.length_eq] at v
  omega

theorem nonedge_charge (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (u : b∈A) (v : c∈A) (w : ¬live b c) :
    A.length+Shorelark.degree A b+Shorelark.degree A c≤CometInd.edges A+1 := by
  obtain ⟨B,t⟩ := front u v (by rintro rfl;exact w (clique rfl))
  simpa [adj,Redbird.cost,w] using pair_charge h z s t

end Ternary.Longclaw
