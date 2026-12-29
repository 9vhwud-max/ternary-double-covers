import Ternary.PinkfootEndpoints

/-! A thin window makes each of its edges clean. -/
namespace Ternary.Pinkfoot
open Lower Chart
set_option maxHeartbeats 3790000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem single {A : List (Box d)} (w : a∈A) (g : Mark b a x)
    (e : total A (lit x b)=1) {k : Box d} (z : k∈A) (v : Mark b k x) : k=a := by
  apply Classical.byContradiction
  intro p
  obtain ⟨B,r⟩ := front z w p
  unfold Mark at v g
  rw [total_perm r,total_cons,total_cons,v,g] at e
  omega

theorem link (h : CometCore.Twice L) (p : Thin L x) (u : b∈L) (v : c∈L)
    (m : Mark b c x) : Clean L b c x := by
  obtain ⟨A,q,j,k,e⟩ := endpoints h p u v m
  obtain ⟨a,t,g⟩ := witness (show total A (lit x b)≠0 by omega)
  have w : a∈L := q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t))
  have l : Mark b a x := by unfold Mark lit;unfold lit at g;omega
  have r : Mark c a x := by
    have z := Sandgrouse.row_even h a x
    rw [total_perm q,total_cons,total_cons,litSwap x a b,litSwap x a c] at z
    have y := incident t x
    have f : oddHit x a=0 := by
      have y := diag_off p w
      rw [lit,loop] at y
      exact y
    rw [f,e] at y
    have := member (lit x c) t
    unfold Mark at l ⊢
    omega
  have bc : b≠c := by rintro rfl; exact Nat.zero_ne_one ((diag_off p u).symm.trans m)
  have ba : b≠a := by rintro rfl; exact Nat.zero_ne_one ((diag_off p u).symm.trans l)
  have ca : c≠a := by rintro rfl; exact Nat.zero_ne_one ((diag_off p v).symm.trans r)
  refine ⟨a,u,v,w,bc,ba,ca,⟨m,l,r⟩,?_⟩
  intro i n f g' s
  have y := List.mem_of_ne_of_mem (Ne.symm g')
    (List.mem_of_ne_of_mem (Ne.symm f) (q.mem_iff.mp n))
  exact s.elim (single t l j y) (single t r k y)

end Ternary.Pinkfoot
