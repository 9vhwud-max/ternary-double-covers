import Ternary.TreetopRing

/-! Choose any oriented edge of the pentagon without changing the list. -/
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
theorem Ring.turn (k : Ring L x a b c r s) : Ring L x b c r s a := by
  obtain ⟨⟨A,p⟩,j,l,n,f,g⟩ := k
  refine ⟨⟨A,p.trans ?_⟩,l,n,f,g,j⟩
  have v := (List.Perm.swap s a A).cons r
  have w := ((List.Perm.swap r a _).trans v).cons c
  have z := ((List.Perm.swap c a _).trans w).cons b
  exact (List.Perm.swap b a _).trans z

theorem Ring.back (k : Ring L x a b c r s) : Ring L x b a s r c := by
  obtain ⟨⟨A,p⟩,j,l,n,f,g⟩ := k
  refine ⟨⟨A,p.trans ?_⟩,?_,?_,?_,?_,?_⟩
  · have v := (List.Perm.swap s r A).cons c
    have w := v.trans ((List.Perm.swap s c _).trans ((List.Perm.swap r c A).cons s))
    exact (List.Perm.swap b a _).trans ((w.cons a).cons b)
  all_goals rw [litSwap];assumption

theorem Ring.inside (k : Ring L x a b c r s) : a∈L ∧ b∈L ∧ c∈L ∧ r∈L ∧ s∈L := by
  obtain ⟨A,p⟩ := k.1
  simp [p.mem_iff]

theorem Ring.chord (k : Ring L x a b c r s) (v : Five L x) : lit x a c=0 := by
  obtain ⟨⟨A,p⟩,j,l,n,f,g⟩ := k
  have m := v.2
  rw [litSwap x s a] at g
  rw [count_perm p] at m
  simp only [duos,total_cons] at m
  omega

theorem Ring.nearby (k : Ring L x a b c r s) (v : Five L x)
    (w : p∈L) (j : Mark a p x) : p=b ∨ p=s := by
  have z := k.chord v
  have g := k.back.turn.chord v
  obtain ⟨⟨A,q⟩,f,l,m,n,o⟩ := k
  have t := v.2
  rw [litSwap x s a] at o
  rw [count_perm q] at t
  simp only [duos,total_cons] at t
  unfold Mark at j
  rcases List.mem_cons.mp (q.mem_iff.mp w) with rfl|u
  · have := off v.1 w;omega
  simp only [List.mem_cons] at u
  rcases u with rfl|rfl|rfl|rfl|u
  · exact .inl rfl
  · omega
  · omega
  · exact .inr rfl
  have := member (lit x a) u
  omega

end Ternary.Treetop
