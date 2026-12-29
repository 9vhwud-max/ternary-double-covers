import Ternary.RedbirdSubtract

/-! Extending a family of witnesses for a lower bound on the partition. -/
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
/-- Test points, at most one of which can be hit by a box disjoint from c. -/
structure Test (b c : Box d) (P : List (Point d)) : Prop where
  size : P.length=depth b c
  test : ∀ p∈P, hit b p≠0 ∧ hit c p=0
  sparse : ∀ a, ¬live a c → total P (hit a)≤1

def extend (i : Fin 3) (P : List (Point d)) : List (Point (d+1)) :=
  P.map (fun p => (i,p))

theorem extend_sum (s : Side) (i : Fin 3) (P : List (Point d)) (a : Box d) :
    total (extend i P) (hit (d:=d+1) (s,a))=s.hit i*total P (hit a) := by
  induction P with
  | nil => exact (Nat.mul_zero _).symm
  | cons p P ih =>
    change s.hit i*hit a p+total (extend i P) (hit (d:=d+1) (s,a))=_
    rw [ih,total_cons,Nat.mul_add]

theorem extension {P : List (Point d)} {i : Fin 3}
    (z : Test b c P) (u : s.hit i ≠ 0) (v : t.hit i ≠ 0) :
    (extend i P).length=P.length ∧
    (∀ p∈extend i P, hit (d:=d+1) (s,b) p≠0 ∧ hit (d:=d+1) (t,c) p=0) ∧
    ∀ r a, ¬live (d:=d+1) (r,a) (t,c) →
      total (extend i P) (hit (d:=d+1) (r,a))≤1 := by
  refine ⟨@List.length_map (Point d) (Point (d+1)) P _,?_,?_⟩
  · intro p w
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp w
    exact ⟨Nat.mul_ne_zero u (z.test q m).1,by simp [hit,(z.test q m).2]⟩
  intro r a w
  rw [extend_sum]
  by_cases h : r.hit i=0
  · simp [h]
  have y : ¬live a c := by
    rintro ⟨q,k⟩
    apply w
    refine ⟨(i,q),?_⟩
    rw [Forktail.product]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero h v) k
  have e : r.hit i=0 ∨ r.hit i=1 := by
    clear w h u v
    cases r <;> rename_i j <;> revert i j <;> decide +kernel
  rw [e.resolve_left h,Nat.one_mul]
  exact z.sparse a y

end Ternary.Redbird
