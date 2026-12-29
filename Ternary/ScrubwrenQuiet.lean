import Ternary.ScrubwrenSides

/-! Every surviving edge on a scarce row is quiet. -/
namespace Ternary.Scrubwren
open Lower Chart
set_option maxHeartbeats 3810000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem quiet (p : Scarce L x) (u : b∈L) (v : c∈L)
    (m : silent x b c≠0) : Quiet L b c x := by
  obtain ⟨e,hb,hc,eb⟩ := fact m
  obtain ⟨A,q,j,k,w⟩ := sides p u v e
  obtain ⟨a,t,g⟩ := witness (show total A (silent x b)≠0 by omega)
  have n : a∈L := q.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t))
  obtain ⟨r,_,ha,ba⟩ := fact g
  have y : silent x c a≠0 := by
    have z := even p n
    rw [total_perm q,total_cons,total_cons,DawnCut.sym x a b,DawnCut.sym x a c] at z
    have := rowBudget (DawnCut.sym x) t (diag x a)
    omega
  obtain ⟨l,_,_,ca⟩ := fact y
  have bc : b≠c := by rintro rfl; exact m (diag x b)
  have h : b≠a := by rintro rfl; exact g (diag x b)
  have f : c≠a := by rintro rfl; exact y (diag x c)
  refine ⟨a,u,v,n,bc,h,f,⟨eb,ba,ca⟩,hb,hc,ha,?_⟩
  intro i o m' v' hi s
  have z := List.mem_of_ne_of_mem (Ne.symm v')
    (List.mem_of_ne_of_mem (Ne.symm m') (q.mem_iff.mp o))
  rcases s with s|s
  · exact only_one t r j z (by rw [silent,ite_eq_left ⟨hb,hi⟩];exact s)
  exact only_one t l k z (by rw [silent,ite_eq_left ⟨hc,hi⟩];exact s)

end Ternary.Scrubwren
