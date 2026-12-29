import Ternary.GreenthroatJoint

/-! A physical cut without edges passes zero-or-two multiplicity to each side. -/
namespace Ternary.Ploverling
open Lower Chart
set_option maxHeartbeats 4510000
set_option maxRecDepth 4516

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
/-- Disjoint on the original points, not on windows. -/
def Apart (A B : List (Box d)) := ∀ b∈A, ∀ c∈B, ¬live b c

structure Split (L A B : List (Box d)) : Prop where
  perm : L.Perm (A++B)
  sep : Apart A B

theorem Apart.rev (g : Apart A B) : Apart B A := by
  intro c u b v h
  apply g b v c u
  simpa only [live,inter,Nat.mul_comm] using h

theorem Split.rev (s : Split L A B) : Split L B A :=
  ⟨s.perm.trans List.perm_append_comm,s.sep.rev⟩

theorem plus (A B : List (Box d)) (f : Box d → Nat) :
    total (A++B) f=total A f+total B f := by
  induction A with
  | nil => simp
  | cons b A ih => rw [List.cons_append,total_cons,ih,total_cons,Nat.add_assoc]

theorem Split.sum (g : Split L A B) (f : Box d → Nat) :
    total L f=total A f+total B f := by
  rw [total_perm g.perm,plus]

theorem Split.mass (g : Split L A B) (p : Point d) :
    tally L p=tally A p+tally B p :=
  g.sum fun b => hit b p

theorem Apart.empty (g : Apart A B) (p : Point d) :
    tally A p=0 ∨ tally B p=0 := by
  by_cases z : tally A p=0
  · exact .inl z
  apply Or.inr
  apply Classical.byContradiction
  intro u
  obtain ⟨b,v,i⟩ := CometInd.witness (f:=fun b => hit b p) z
  obtain ⟨c,w,j⟩ := CometInd.witness (f:=fun c => hit c p) u
  exact g b v c w ⟨p,Nat.mul_ne_zero i j⟩

theorem Split.left (g : Split L A B) (h : CometCore.Twice L) : CometCore.Twice A := by
  intro p
  have := g.mass p
  have := g.sep.empty p
  have := h p
  omega

theorem Split.size (g : Split L A B) : L.length=A.length+B.length :=
  g.perm.length_eq.trans (List.length_append ..)

end Ternary.Ploverling
