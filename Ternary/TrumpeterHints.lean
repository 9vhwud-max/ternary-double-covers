import Ternary.WhimbrelGap

/-! Record all triangle apices visible within one step. -/
namespace Ternary.Trumpeter
open Lower Chart
set_option maxHeartbeats 3930000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
def Hint (L : List (Box d)) (x : Window d) (a b p : Box d) : Prop :=
  ∃ y, Near (plan a b) x y ∧ Thin L y ∧ Apex L a b p y

def Clash (L : List (Box d)) (x : Window d) (a b : Box d) : Prop :=
  ∃ p r, Hint L x a b p ∧ Hint L x a b r ∧ p≠r

theorem flip_tip (z : Apex L a b p y) : Apex L b a p y := by
  obtain ⟨i,j,k,n,l,t,⟨u,v,w⟩,f⟩ := z
  exact ⟨j,i,k,Ne.symm n,t,l,⟨mark_rev u,w,v⟩,fun a b c r p => f a b r c p.symm⟩

theorem Hint.rev (z : Hint L x a b p) : Hint L x b a p := by
  obtain ⟨y,h,n,w⟩ := z
  exact ⟨y,plan_rev a b ▸ h,n,flip_tip w⟩

theorem Clash.rev (z : Clash L x a b) : Clash L x b a := by
  obtain ⟨p,r,u,v,e⟩ := z
  exact ⟨p,r,u.rev,v.rev,e⟩

theorem leftover (h : CometCore.Twice L) (n : Thin L y) (z : Apex L a b p y)
    (u : r∈L) (v : s∈L) (i : a≠r) (j : b≠r) (k : a≠s) (l : b≠s) :
    ¬Mark r s y := by
  obtain ⟨A,q,_,_,w⟩ := endpoints h n z.1 z.2.1 z.2.2.2.2.2.2.1.1
  have ur : r∈A := List.mem_of_ne_of_mem (Ne.symm j)
    (List.mem_of_ne_of_mem (Ne.symm i) (q.mem_iff.mp u))
  have vs : s∈A := List.mem_of_ne_of_mem (Ne.symm l)
    (List.mem_of_ne_of_mem (Ne.symm k) (q.mem_iff.mp v))
  have f : oddHit y r≤count L y := member _ u
  have := CometInd.incident ur y
  have := member (lit y r) vs
  have := n.1
  unfold Mark
  omega

end Ternary.Trumpeter
