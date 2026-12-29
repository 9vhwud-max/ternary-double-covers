import Ternary.LongclawPartition

/-! The directed pair budget forces two cuts at order five. -/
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
theorem two (b c : Box d) :
    ∃ N, Partition [b,c] N ∧ N.length=1+Redbird.cost b c := by
  obtain ⟨A,g,f⟩ := Redbird.diff b c
  refine ⟨c::A,?_,by rw [List.length_cons,g,Nat.add_comm]⟩
  intro p
  have r := f p
  have y : tally [b,c] p=hit b p+(hit c p+0) := rfl
  have e : tally (c::A) p=hit c p+tally A p := rfl
  rcases CometCore.hitBit b p with v|v <;> rcases CometCore.hitBit c p with k|k <;>
    rw [v,k] at r <;> omega

theorem two_cost (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L (b::c::B) C) :
    (b::c::B).length≤Redbird.cost b c+CometInd.edges B := by
  obtain ⟨N,u,g⟩ := two b c
  have v := budget (A:=[b,c]) (B:=B) h z s u (by simp)
  rw [g] at v
  change (b::c::B).length < _ at v
  omega

theorem at_five (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : A.length=5) (t : A.Perm (b::c::B)) :
    2≤depth b c := by
  have v := two_cost h z (reindex s t)
  have e := clique_five h z s p b (t.mem_iff.mpr (by simp)) c (t.mem_iff.mpr (by simp))
  rw [Redbird.cost,ite_eq_left e,←t.length_eq] at v
  have r : B.length=3 := by rw [t.length_eq,List.length_cons,List.length_cons] at p;omega
  have a := (EmberLift.tight B).1
  rw [r] at a
  omega

end Ternary.Longclaw
