import Ternary.TreetopEven

/-! Both ends of a selected edge have exactly one remaining incidence. -/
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
theorem first_edge (e : count L x=0) (v : duos L (lit x)≠0) :
    ∃ p q A, L.Perm (p::q::A) ∧ lit x p q=1 := by
  obtain ⟨p,h,q,j,m⟩ := find_edge v
  obtain ⟨A,u⟩ := front h j (by rintro rfl;have := off e h;omega)
  exact ⟨p,q,A,u,m⟩

theorem balanced (h : CometCore.Twice L) (v : Five L x) (q : L.Perm (b::c::A))
    (m : lit x b c=1) :
    total A (lit x b)=1 ∧ total A (lit x c)=1 ∧ duos A (lit x)=2 := by
  have r := Sandgrouse.row_even h b x
  have s := Sandgrouse.row_even h c x
  have t := v.2
  have l := off v.1 (q.mem_iff.mpr (List.mem_cons_self ..))
  have g := off v.1 (q.mem_iff.mpr (List.mem_cons_of_mem b (List.mem_cons_self ..)))
  rw [total_perm q,total_cons,total_cons,l,m] at r
  rw [total_perm q,total_cons,total_cons,g,litSwap x c b,m] at s
  rw [count_perm q,duos,total_cons,duos,m] at t
  by_cases z : duos A (lit x)=0
  · have eq (a) (k : a∈A) : lit x b a=lit x c a := by
      have j := Sandgrouse.row_even h a x
      rw [total_perm q,total_cons,total_cons,litSwap x a b,litSwap x a c] at j
      have n := CometInd.incident k x
      have y : oddHit x a≤count L x :=
        member _ (q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ k)))
      have := v.1
      have := bit x b a
      have := bit x c a
      omega
    have := total_le A (lit x b) (lit x c) (fun _ k => Nat.le_of_eq (eq _ k))
    have := total_le A (lit x c) (lit x b) (fun _ k => Nat.le_of_eq (eq _ k).symm)
    omega
  omega

end Ternary.Treetop
