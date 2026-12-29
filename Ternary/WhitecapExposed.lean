import Ternary.WhitecapEscape

/-! A side mismatch forces a missing edge, even without full support. -/
namespace Ternary.Whitecap
open Lower Chart
set_option maxHeartbeats 4580000
set_option maxRecDepth 4586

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
theorem visible (h : CometCore.Twice L) (u : b∈L) (v : c∈L)
    (s : Escape b c) : ∃ a∈L, live b a ∧ ¬live a c := by
  obtain ⟨p,q,r,t,i,j,f⟩ := s
  obtain ⟨A,g⟩ := front u v (by rintro rfl;contradiction)
  have m : tally L q=hit b q+(hit c q+tally A q) :=
    total_perm g (fun a => hit a q)
  have n : tally L p=hit b p+(hit c p+tally A p) :=
    total_perm g (fun a => hit a p)
  have w := h q
  have e := Sandgrouse.ceiling h p
  have := CometCore.hitBit b q
  apply Classical.byContradiction
  intro z
  have y (a) (k : a∈A) : hit a q=0 := by
    apply Classical.byContradiction
    intro o
    have x : live a c := Classical.byContradiction fun l =>
      z ⟨a,g.mem_iff.mpr (by simp [k]),⟨q,Nat.mul_ne_zero i o⟩,l⟩
    have := f a x o
    have l : hit a p ≤ tally A p := member (fun a => hit a p) k
    omega
  have : tally A q=0 := by
    change total A (fun a => hit a q)=0
    rw [Sittella.sum_eq y,total_const,Nat.zero_mul]
  omega

theorem exposed (h : CometCore.Twice L) (u : b∈L) (v : c∈L) (p : live b c)
    (s : StepOut b c) : ∃ a∈L, live b a ∧ ¬live a c :=
  visible h u v (escape p s)

theorem pure_clique (h : CometCore.Twice L) (z : EmberLift.Clique L)
    (u : b∈L) (v : c∈L) : key b=key c := by
  apply homogeneous_key (z b u c v)
  intro e
  rcases directions e with r|r
  · obtain ⟨a,w,_,f⟩ := exposed h u v (z b u c v) r
    exact f (z a w c v)
  obtain ⟨a,w,_,f⟩ := exposed h v u (z c v b u) r
  exact f (z a w b u)

end Ternary.Whitecap
