import Ternary.TreetopNeighbours

/-! After four vertices, two links remain and both return to the path. -/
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
theorem last_pair (h : CometCore.Twice L) (v : Five L x)
    (q : L.Perm (b::c::r::s::A)) (m : lit x b c=1)
    (j : lit x b r=1) (k : lit x c s=1) :
    total A (lit x b)=0 ∧ total A (lit x c)=0 ∧
    total A (lit x r)=1 ∧ total A (lit x s)=1 ∧ duos A (lit x)=0 := by
  obtain ⟨f,g,a⟩ := balanced h v q m
  rw [total_cons,total_cons] at f g
  rw [duos,duos,total_cons] at a
  have p := Sandgrouse.row_even h r x
  have w := Sandgrouse.row_even h s x
  have i : r∈L ∧ s∈L := by simp [q.mem_iff]
  have z := off v.1 i.1
  have y := off v.1 i.2
  simp only [total_perm q,total_cons,litSwap x r b,litSwap x r c,litSwap x s b,
    litSwap x s c,litSwap x s r,z,y] at p w
  have o := bit x r s
  by_cases e : duos A (lit x)=1
  · obtain ⟨l,u,t,ut,d⟩ := find_edge (show duos A (lit x)≠0 by omega)
    have sub : l∈L := q.mem_iff.mpr (by simp [u])
    have n : oddHit x l≤count L x := member _ sub
    have := v.1
    have := CometInd.incident u x
    have := Sandgrouse.row_even h l x
    simp only [total_perm q,total_cons,litSwap x l b,litSwap x l c,
      litSwap x l r,litSwap x l s] at this
    have := member (lit x b) u
    have := member (lit x c) u
    have := member (lit x r) u
    have := member (lit x s) u
    have := member (lit x l) ut
    omega
  omega

end Ternary.Treetop
