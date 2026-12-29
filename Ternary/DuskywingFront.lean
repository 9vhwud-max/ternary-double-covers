import Ternary.DuskywingApex
import Ternary.SandgrouseMark

/-! Move the selected edge forward; three distinct boxes have no common point. -/
namespace Ternary.Duskywing
open Lower Chart
set_option maxHeartbeats 3780000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem total_perm {α : Type} {S V : List α} (e : S.Perm V) (f : α → Nat) :
    total S f=total V f := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b V => simp only [total_cons];omega
  | trans _ _ ih ij => exact ih.trans ij

theorem front (u : b∈L) (v : c∈L) (e : b≠c) :
    ∃ A, L.Perm (b::c::A) := by
  have p := List.perm_cons_erase u
  have q := List.mem_of_ne_of_mem (Ne.symm e) (p.mem_iff.mp v)
  exact ⟨_,p.trans ((List.perm_cons_erase q).cons b)⟩

theorem apart (h : CometCore.Twice L) (u : b∈L) (v : c∈L) (w : a∈L)
    (e : b≠c) (f : b≠a) (g : c≠a) : ¬Triple b c a := by
  rintro ⟨z,i,j,k⟩
  obtain ⟨A,p⟩ := front u v e
  have n := List.mem_of_ne_of_mem (Ne.symm g)
    (List.mem_of_ne_of_mem (Ne.symm f) (p.mem_iff.mp w))
  have t : total L (fun b => hit b z)≤2 := Sandgrouse.ceiling h z
  rw [total_perm p,total_cons,total_cons] at t
  have y := member (fun b => hit b z) n
  omega

end Ternary.Duskywing
