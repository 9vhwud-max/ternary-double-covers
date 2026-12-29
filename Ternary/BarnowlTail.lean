import Ternary.CoucalMinimal

/-! Five ordinary occurrences are necessary in every nonempty isolated part. -/
namespace Ternary.Barnowl
open Lower Chart
set_option maxHeartbeats 4570000
set_option maxRecDepth 4576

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
theorem tail (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L (A++B) C) (u : Independent A)
    (p : 0 < (A++B).length) : 4≤B.length := by
  have t := obstruction h z s u p
  have v := (EmberLift.tight B).1
  by_cases w : 4≤B.length
  · exact w
  have := Nat.mul_le_mul_left B.length (show B.length≤3 by omega)
  omega

theorem at_least_five (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : 0<A.length) : 5≤A.length := by
  cases A with
  | nil => contradiction
  | cons b A =>
    have v : Independent [b] := by
      intro x
      have := CometCore.hitBit b x
      simp [tally]
      omega
    have t := tail (A:=[b]) (B:=A) h z s v p
    rw [List.length_cons]
    omega

theorem reindex (s : Ploverling.Split L A C) (g : A.Perm B) : Ploverling.Split L B C :=
  ⟨s.perm.trans (g.append_right _),fun b u => s.sep b (g.mem_iff.mpr u)⟩

theorem clique_five (h : DawnMix.Mixed L M) (z : Reduced L M)
    (s : Ploverling.Split L A C) (p : A.length=5) : EmberLift.Clique A := by
  intro b u c v
  apply Classical.byContradiction
  intro n
  obtain ⟨B,w⟩ := front u v (by rintro rfl;exact n (clique rfl))
  have m : Independent [b,c] := by
    intro x
    have e : hit b x * hit c x=0 := Classical.byContradiction fun i => n ⟨x,i⟩
    change hit b x+(hit c x+0)≤1
    rcases CometCore.hitBit b x with a|a <;> rcases CometCore.hitBit c x with k|k <;>
      rw [a,k] at e ⊢ <;> omega
  have r := tail (A:=[b,c]) (B:=B) h z (reindex s w) m (by simp)
  rw [w.length_eq,List.length_cons,List.length_cons] at p
  omega

end Ternary.Barnowl
