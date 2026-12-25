import Ternary.FinchArrays

/-! Ten prices instead of an ordered sum on five labels. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail Magpie
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

def direct (p : Ten) :=
  8*present p.a+8*present p.b+8*present p.c+6*present p.d+
    8*present p.e+8*present p.f+6*present p.g+8*present p.h+
    6*present p.i+6*present p.j

def coin (x y z : Nat) := present x + present y + present z
def fund (r x y z : Nat) := capital (coin x y z) (x+y+z) (present y*r+present z*r)
def offer3 (r x y z q : Nat) :=
  charge3 (coin x y z) (x+y+z) (present y*r+present z*r) q

def ledger (p : Ten) :=
  fund 0 p.a p.b p.e+fund 0 p.a p.c p.f+
    fund 1 p.a p.d p.g+fund 0 p.b p.c p.h+
    fund 1 p.b p.d p.i+fund 1 p.c p.d p.j+
    fund 0 p.e p.f p.h+fund 1 p.e p.g p.i+
    fund 1 p.f p.g p.j+fund 1 p.h p.i p.j

def bonus3 (p q : Ten) :=
  offer3 0 p.a p.b p.e q.a+offer3 0 p.a p.c p.f q.b+
    offer3 1 p.a p.d p.g q.c+offer3 0 p.b p.c p.h q.d+
    offer3 1 p.b p.d p.i q.e+offer3 1 p.c p.d p.j q.f+
    offer3 0 p.e p.f p.h q.g+offer3 1 p.e p.g p.i q.h+
    offer3 1 p.f p.g p.j q.i+offer3 1 p.h p.i p.j q.j

theorem direct_eq (L : List (Box 5)) (fr : Zinc.Five s i j k l) :
    plane (seen L s) = 2*direct (pairs5 L i j k l s) := by
  rw [double_sum fr _ (seen_rev L s) (fun i => by simp [seen,want])]
  have a (n x : Nat) : (if n=0 then 0 else x)=x*present n := by
    unfold present; by_cases e : n=0
    · simp [e]
    simp [e,show 0<n from by omega]
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [pairs5,edgeList,Spruce.mass,direct,seen,want,si.symm,sj.symm,sk.symm,sl.symm,ij,ik,il,jk,jl,kl,
    or_false,or_true,ite_false,ite_true,a]

theorem ledger_eq (L : List (Box 5)) (fr : Zinc.Five s i j k l) :
    sumT (stock L s) = 6*ledger (pairs5 L i j k l s) := by
  change sumT (restrict3 (value3 L s))=_
  rw [triple_sum fr _ (stock12 L s) (stock23 L s)]
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [faceList,Spruce.mass,ledger,pairs5,edgeList,value3,mark,base,coin,fund,
    si.symm,sj.symm,sk.symm,sl.symm,ite_false,ite_true,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul,
    Nat.mul_one,Nat.mul_zero]

theorem bonus_eq (L : List (Box 5)) (fr : Zinc.Five s i j k l) :
    sumT (pay L s) = 6*bonus3 (pairs5 L i j k l s) (triples5 L i j k l s) := by
  change sumT (restrict3 (price L s))=_
  rw [triple_sum fr _ (price12 L s) (price23 L s)]
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [faceList,Spruce.mass,bonus3,pairs5,edgeList,triples5,price,mark,base,coin,offer3,
    si.symm,sj.symm,sk.symm,sl.symm,ite_false,ite_true,Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.one_mul,
    Nat.mul_one,Nat.mul_zero]

end Ternary.Finch
