import Ternary.RedbirdWitnesses

/-! Exact minimum cost, tested even against overlapping coverings avoiding the forbidden box. -/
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
theorem capacity {P : List (Point d)} (t : Test b c P)
    (q : ∀ a∈L, ¬live a c) : total P (tally L)≤L.length := by
  induction L with
  | nil =>
    have e : tally ([] : List (Box d))=fun _ => 0 := rfl
    rw [e,total_const,Nat.zero_mul]
    exact Nat.zero_le _
  | cons a L ih =>
    have e : tally (a::L)=fun p => hit a p+tally L p := rfl
    have m := ih (fun a u => q a (.tail _ u))
    have r := t.sparse a (q a (.head _))
    rw [e,total_plus,List.length_cons]
    omega

/-- Even allowing overlaps does not reduce the cost of covering the difference. -/
theorem minimal (v : live b c) (h : ∀ p, hit b p≠0 → hit c p=0 → 1≤tally L p)
    (q : ∀ a∈L, ¬live a c) : depth b c≤L.length := by
  obtain ⟨P,t⟩ := tests v
  have u : total P (fun _ => 1) ≤ total P (tally L) :=
    total_le P _ _ fun p w => h p (t.test p w).1 (t.test p w).2
  rw [total_const,Nat.one_mul,t.size] at u
  exact Nat.le_trans u (capacity t q)

theorem optimal (g : ∀ p, tally L p+hit b p*hit c p=hit b p) :
    cost b c ≤ L.length := by
  have w (p) (r : hit b p≠0) (f : hit c p=0) : 1≤tally L p := by
    have := g p
    rw [f,Nat.mul_zero] at this
    omega
  by_cases v : live b c
  · rw [cost,ite_eq_left v]
    apply minimal v w
    rintro a i ⟨p,z⟩
    have k := Nat.mul_ne_zero_iff.mp z
    have y : hit c p=1 := (CometCore.hitBit c p).resolve_left k.2
    have l := g p
    rw [y,Nat.mul_one] at l
    have j : hit a p≤tally L p := member (fun a => hit a p) i
    omega
  obtain ⟨p,y⟩ := clique (b:=b) rfl
  have f := (Nat.mul_ne_zero_iff.mp y).1
  have u := w p f (Classical.byContradiction fun m => v ⟨p,Nat.mul_ne_zero f m⟩)
  cases L with
  | nil => exact False.elim (Nat.not_succ_le_zero _ u)
  | cons a L => simp [cost,v]

end Ternary.Redbird
