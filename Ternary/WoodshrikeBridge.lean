import Ternary.OriolefinchStar

/-! Lists of all nonempty cross intersections between two parts. -/
namespace Ternary.Woodshrike
open Lower Chart
set_option maxHeartbeats 4890000
set_option maxRecDepth 4896

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch

/-- Physical edge count between two sublists, without a disjointness hypothesis. -/
noncomputable def bridge (D A : List (Box d)) := total D (fun b => total A (adj b))

theorem bridge_le (D A : List (Box d)) : bridge D A≤D.length*A.length := by
  have e : ∀ b∈D, total A (adj b)≤A.length := by
    intro b _
    have t := total_le A (adj b) (fun _ => 1) (by intro a _;unfold adj;split <;> decide)
    rw [total_const] at t
    omega
  have u := total_le D (fun b => total A (adj b)) (fun _ => A.length) e
  rw [total_const,Nat.mul_comm] at u
  exact u

theorem bridge_cells (D A : List (Box d)) :
    ∃ X : List (Box d), X.length=bridge D A ∧ ∀ p, tally X p=tally D p*tally A p := by
  induction D with
  | nil => exact ⟨[],rfl,by simp [tally]⟩
  | cons b D ih =>
    obtain ⟨Y,m,u⟩ := ih
    obtain ⟨Z,n,v⟩ := row_cells b A
    refine ⟨Z++Y,by rw [List.length_append,m,n];rfl,?_⟩
    intro p
    have w : tally (Z++Y) p=tally Z p+tally Y p := by simp [tally]
    rw [w,u,v]
    change _=(hit b p+tally D p)*tally A p
    rw [Nat.add_mul]

theorem split_tally (A B : List (Box d)) (p : Point d) :
    tally (A++B) p=tally A p+tally B p := by simp [tally]

end Ternary.Woodshrike
