import Ternary.FinchSieve

/-! All ten pair inequalities evaluated on the same ten triple multiplicities. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

def cut (a x y z : Nat) := (a+2*x+2*y+4*z)/3

def rows (p q : Ten) := decide (
    (18≤0+4*p.a+2*(cut 3 p.d p.g q.c+cut 0 p.b p.e q.a+cut 0 p.c p.f q.b)) ∧
    (18≤0+4*p.b+2*(cut 3 p.d p.i q.e+cut 0 p.a p.e q.a+cut 0 p.c p.h q.d)) ∧
    (18≤0+4*p.c+2*(cut 3 p.d p.j q.f+cut 0 p.a p.f q.b+cut 0 p.b p.h q.d)) ∧
    (18≤6+4*p.d+2*(cut 0 p.a p.g q.c+cut 0 p.b p.i q.e+cut 0 p.c p.j q.f)) ∧
    (18≤0+4*p.e+2*(cut 3 p.g p.i q.h+cut 0 p.a p.b q.a+cut 0 p.f p.h q.g)) ∧
    (18≤0+4*p.f+2*(cut 3 p.g p.j q.i+cut 0 p.a p.c q.b+cut 0 p.e p.h q.g)) ∧
    (18≤6+4*p.g+2*(cut 0 p.a p.d q.c+cut 0 p.e p.i q.h+cut 0 p.f p.j q.i)) ∧
    (18≤0+4*p.h+2*(cut 3 p.i p.j q.j+cut 0 p.b p.c q.d+cut 0 p.e p.f q.g)) ∧
    (18≤6+4*p.i+2*(cut 0 p.b p.d q.e+cut 0 p.e p.g q.h+cut 0 p.h p.j q.j)) ∧
    (18≤6+4*p.j+2*(cut 0 p.c p.d q.f+cut 0 p.f p.g q.i+cut 0 p.h p.i q.j)))

set_option maxHeartbeats 4800000 in
theorem row_test (H : Hub L s o) (fr : Zinc.Five s i j k l) :
    rows (pairs5 L i j k l s) (triples5 L i j k l s)=true := by
  have ff := fr
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  have h01 := pair_budget H.double ij
  have h02 := pair_budget H.double ik
  have h03 := pair_budget H.double il
  have h04 := pair_budget H.double si.symm
  have h12 := pair_budget H.double jk
  have h13 := pair_budget H.double jl
  have h14 := pair_budget H.double sj.symm
  have h23 := pair_budget H.double kl
  have h24 := pair_budget H.double sk.symm
  have h34 := pair_budget H.double sl.symm
  simp only [Zinc.five_sum ff,allowance,ij,(Ne.symm ij),ik,(Ne.symm ik),
    il,(Ne.symm il),(Ne.symm si),jk,(Ne.symm jk),jl,(Ne.symm jl),
    sj,(Ne.symm sj),kl,(Ne.symm kl),sk,(Ne.symm sk),sl,(Ne.symm sl),
    ne_eq,not_true_eq_false,not_false_eq_true,true_and,false_and,and_false,
    ite_true,ite_false,Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L s j,Xij_symm L l k,Xij_symm L s k,Xij_symm L s l,
    count12 L j i,
    count12 L k i,
    count12 L l i,
    count12 L k j,count23 L _ k j,
    count12 L l j,count23 L _ l j,
    count23 L _ s j,
    count12 L l k,count23 L _ l k,
    count23 L _ s k,
    count23 L _ s l,
    H.noPoints,H.center,H.rest i si.symm,H.rest j sj.symm,H.rest k sk.symm,H.rest l sl.symm,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  unfold rows; apply decide_eq_true
  simp only [cut,pairs5,triples5,edgeList,faceList,Nat.zero_add]
  exact ⟨h01,h02,h03,h04,h12,h13,h14,h23,h24,h34⟩

end Ternary.Merlin
