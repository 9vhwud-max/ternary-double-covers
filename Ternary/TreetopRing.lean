import Ternary.TreetopTwo

/-! The five surviving edges form a pentagon on occurrences. -/
namespace Ternary.Treetop
open Lower Chart
set_option maxHeartbeats 3910000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem bridge (h : CometCore.Twice L) (v : Five L x)
    (q : L.Perm (b::c::r::s::A)) (m : lit x b c=1)
    (j : lit x b r=1) (k : lit x c s=1) :
    ∃ t∈A, lit x r t=1 ∧ lit x s t=1 := by
  obtain ⟨f,g,w,_,z⟩ := last_pair h v q m j k
  obtain ⟨t,u,d⟩ := witness (show total A (lit x r)≠0 by omega)
  have sub : t∈L := q.mem_iff.mpr (by simp [u])
  have n : oddHit x t≤count L x := member _ sub
  have := v.1
  have := CometInd.incident u x
  have a := Sandgrouse.row_even h t x
  simp only [total_perm q,total_cons,litSwap x t b,litSwap x t c,
    litSwap x t r,litSwap x t s] at a
  have := member (lit x b) u
  have := member (lit x c) u
  have := bit x r t
  have := bit x s t
  exact ⟨t,u,by omega,by omega⟩

def Ring (L : List (Box d)) (x : Window d) (a b c r s : Box d) : Prop :=
  (∃ A, L.Perm (a::b::c::r::s::A)) ∧
    lit x a b=1 ∧ lit x b c=1 ∧ lit x c r=1 ∧ lit x r s=1 ∧ lit x s a=1

theorem cycle_at (h : CometCore.Twice L) (v : Five L x) (q : L.Perm (b::c::A))
    (m : lit x b c=1) : ∃ s t r, Ring L x b c s t r := by
  obtain ⟨r,s,B,p,j,k,_⟩ := neighbours h v q m
  have n := q.trans ((p.cons c).cons b)
  obtain ⟨t,u,g,f⟩ := bridge h v n m j k
  have w := n.trans ((((List.perm_cons_erase u).cons s).cons r).cons c |>.cons b)
  refine ⟨s,t,r,⟨B.erase t,w.trans ?_⟩,m,k,f,?_,?_⟩
  · exact (((List.Perm.swap s r _).trans ((List.Perm.swap t r _).cons s)).cons c).cons b
  · rw [litSwap];exact g
  rw [litSwap];exact j

theorem cycle (h : CometCore.Twice L) (v : Five L x) :
    ∃ a b c r s, Ring L x a b c r s := by
  obtain ⟨b,c,A,q,m⟩ := first_edge v.1 (by have := v.2;omega)
  exact ⟨b,c,cycle_at h v q m⟩

end Ternary.Treetop
