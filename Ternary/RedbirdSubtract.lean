import Ternary.RedbirdStrips

/-! A disjoint partition of the difference of any two physical boxes. -/
namespace Ternary.Redbird
open Lower Chart
set_option maxHeartbeats 4590000
set_option maxRecDepth 4596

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
/-- Actual disjoint partition of the directed difference; a contained box costs zero. -/
theorem subtract (v : live b c) :
    ∃ A : List (Box d), A.length=depth b c ∧
      ∀ p, tally A p+hit b p*hit c p=hit b p := by
  induction d with
  | zero => exact ⟨[],rfl,fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨g,h⟩ := meet_head v
    obtain ⟨A,r,f⟩ := first_piece g b
    obtain ⟨B,q,j⟩ := ih h
    obtain ⟨u,e⟩ := overlap_side g
    let C : List (Box (d+1)) := B.map (fun a => (u,a))
    refine ⟨A++C,by
      have cl : C.length=B.length := @List.length_map (Box d) (Box (d+1)) B _
      rw [List.length_append,r,cl,q]
      rfl,?_⟩
    rintro ⟨i,p⟩
    have y : tally (A++C) (i,p)=tally A (i,p)+tally C (i,p) := by simp [tally]
    rw [y,show tally C (i,p)=u.hit i*tally B p from lift_tally u B i p,e]
    change _ + (s.hit i*hit b p)*(t.hit i*hit c p)=s.hit i*hit b p
    rw [Nat.add_assoc,Nat.mul_mul_mul_comm (s.hit i) (hit b p) (t.hit i) (hit c p),
      ←Nat.mul_add,j,f]

noncomputable def cost (b c : Box d) := if live b c then depth b c else 1

theorem diff (b c : Box d) :
    ∃ A : List (Box d), A.length=cost b c ∧
      ∀ p, tally A p+hit b p*hit c p=hit b p := by
  by_cases v : live b c
  · rw [cost,ite_eq_left v]
    exact subtract v
  refine ⟨[b],by simp [cost,v],fun p => ?_⟩
  have w : hit b p*hit c p=0 := Classical.byContradiction fun y => v ⟨p,y⟩
  simp [tally,w]

end Ternary.Redbird
