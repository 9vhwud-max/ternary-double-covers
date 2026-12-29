import Ternary.PochardWeighted

/-! The internal and external terms in the degree sum. -/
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
noncomputable def remote (b c : Box d) :=
  if key b=key c then 0 else adj b c

theorem separate (b c : Box d) : memberOf b c+remote b c=adj b c := by
  by_cases e : key b=key c
  · simp [memberOf,remote,e,adj,clique e]
  simp [memberOf,remote,e]

theorem internal (L : List (Box d)) (b : Box d) :
    Pochard.size L b+total L (remote b)=total L (adj b) := by
  rw [Pochard.size,←total_plus]
  simp only [separate]

theorem edge_sum (L : List (Box d)) :
    total L (Pochard.size L)+total L (fun b => total L (remote b))=
      L.length+2*CometInd.edges L := by
  rw [←total_plus]
  simp only [internal,Waterthrush.index]
  have z (b : Box d) : adj b b=1 := by simp [adj,clique (b:=b) rfl]
  rw [funext z,total_const,Nat.one_mul]

end Ternary.Redshank
