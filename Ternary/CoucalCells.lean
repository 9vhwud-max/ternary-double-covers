import Ternary.PipipiAverage

/-! Make the edge cells into an actual list of proper boxes. -/
namespace Ternary.Coucal
open Lower Chart
set_option maxHeartbeats 4560000
set_option maxRecDepth 4566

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
/-- Keep each physical edge cell once, with multiplicities of occurrences. -/
theorem row_cells (b : Box d) (L : List (Box d)) :
    ∃ N : List (Box d), N.length=total L (adj b) ∧
      ∀ p, tally N p=hit b p*tally L p := by
  induction L with
  | nil => exact ⟨[],by simp,by simp [tally]⟩
  | cons c L ih =>
    obtain ⟨N,v,g⟩ := ih
    by_cases t : live b c
    · obtain ⟨a,e⟩ := CometInd.meet t
      refine ⟨a::N,by rw [List.length_cons,v,total_cons,adj,ite_eq_left t,Nat.add_comm],?_⟩
      intro p
      change hit a p+tally N p=hit b p*(hit c p+tally L p)
      rw [g,Nat.mul_add,←e]
      rfl
    refine ⟨N,by simp [v,total_cons,adj,t],?_⟩
    intro p
    have w : hit b p*hit c p=0 := Classical.byContradiction fun m => t ⟨p,m⟩
    change tally N p=hit b p*(hit c p+tally L p)
    rw [g,Nat.mul_add,w,Nat.zero_add]

theorem edge_cells (L : List (Box d)) :
    ∃ N : List (Box d), N.length=CometInd.edges L ∧
      ∀ p, 2*tally N p+tally L p=tally L p*tally L p := by
  induction L with
  | nil => exact ⟨[],rfl,by simp [tally]⟩
  | cons b L ih =>
    obtain ⟨N,v,g⟩ := ih
    obtain ⟨A,w,q⟩ := row_cells b L
    refine ⟨A++N,by rw [List.length_append,v,w];rfl,?_⟩
    intro p
    have r : tally (A++N) p=tally A p+tally N p := by simp [tally]
    have s : tally (b::L) p=hit b p+tally L p := rfl
    have := g p
    rw [r,s,q]
    rcases CometCore.hitBit b p with e|e <;> rw [e] <;> grind

end Ternary.Coucal
