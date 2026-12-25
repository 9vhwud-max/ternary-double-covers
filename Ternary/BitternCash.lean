import Ternary.BitternCore

/-! A price of eighty with no distinguished axis. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Hazel (rise atop doublet_sum atop_one atop_pair twins rise_X rise_Xij rise_hits rise_zero rise_next)
open Spruce (Ten)
open Ibis hiding degree
open Wagtail hiding ledger room
open Magpie
open Finch hiding direct bonus3 ledger
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
def direct (p : Ten) :=
  8*present p.a+8*present p.b+8*present p.c+8*present p.d+
    8*present p.e+8*present p.f+8*present p.g+8*present p.h+
    8*present p.i+8*present p.j

def ledger (p : Ten) :=
  fund 0 p.a p.b p.e+fund 0 p.a p.c p.f+
    fund 0 p.a p.d p.g+fund 0 p.b p.c p.h+
    fund 0 p.b p.d p.i+fund 0 p.c p.d p.j+
    fund 0 p.e p.f p.h+fund 0 p.e p.g p.i+
    fund 0 p.f p.g p.j+fund 0 p.h p.i p.j

def bonus3 (p q : Ten) :=
  offer3 0 p.a p.b p.e q.a+offer3 0 p.a p.c p.f q.b+
    offer3 0 p.a p.d p.g q.c+offer3 0 p.b p.c p.h q.d+
    offer3 0 p.b p.d p.i q.e+offer3 0 p.c p.d p.j q.f+
    offer3 0 p.e p.f p.h q.g+offer3 0 p.e p.g p.i q.h+
    offer3 0 p.f p.g p.j q.i+offer3 0 p.h p.i p.j q.j

theorem above {d : Nat} (i : Fin d) : i.succ≠0 := by
  intro h
  have x : i.val+1=0 := congrArg Fin.val h
  omega

theorem unitPrice (H : Raised L A) (i j : Fin 5) (e : i≠j) :
    seen A 0 i.succ j.succ=8*present (Xij L i j) := by
  by_cases a : Xij L i j=0
  · simp [seen,H.edges,a,present]
  simp [seen,H.edges,want,present,e,above,show 0<Xij L i j from by omega,a]

theorem pairCash (H : Raised L A) (fr : Zinc.Five s i j k l) :
    plane (seen A 0) = 2*direct (pairs5 L i j k l s) := by
  rw [reduce2 H,double_sum fr _ (fun i j => seen_rev A 0 i.succ j.succ)
    (fun i => by simp [seen,want])]
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,_⟩ := fr
  simp only [pairs5,edgeList,Spruce.mass,direct,unitPrice H i j ij,unitPrice H i k ik,
    unitPrice H i l il,unitPrice H i s si.symm,unitPrice H j k jk,unitPrice H j l jl,
    unitPrice H j s sj.symm,unitPrice H k l kl,unitPrice H k s sk.symm,unitPrice H l s sl.symm]

def face (L : List (Box 5)) (i j k : Fin 5) :=
  offer3 0 (Xij L i j) (Xij L i k) (Xij L j k) (count L i j k)

theorem oldFace (H : Raised L A) (i j k : Fin 5) :
    cut A i.succ j.succ k.succ=restrict3 (face L) i j k := by
  by_cases e : Distinct i j k
  · obtain ⟨a,b,c⟩ := e
    simp [cut,Skylark.trim,Finch.pay,restrict3,a,b,c,Finch.price,face,H.edges,Finch.mark,base,above,(above i).symm,(above j).symm,(above k).symm,H.faces ⟨a,b,c⟩,
      offer3,coin]
  unfold Distinct at e
  have f : ¬(i.succ≠j.succ ∧ i.succ≠k.succ ∧ j.succ≠k.succ) := by
    simpa only [ne_eq,Fin.succ_inj] using e
  simp only [cut,Skylark.trim,Finch.pay,restrict3,ite_eq_right f,ite_eq_right e,ite_self]

theorem faceCash (H : Raised L A) (fr : Zinc.Five s i j k l) :
    sumT (cut A) = 6*bonus3 (pairs5 L i j k l s) (triples5 L i j k l s) := by
  have a (i j k : Fin 5) : face L i j k=face L j i k := by
    simp only [face,offer3,coin,count12 L i j k,Xij_symm L j i,Nat.mul_zero]
    congr 1 <;> omega
  have b (i j k : Fin 5) : face L i j k=face L i k j := by
    simp only [face,offer3,coin,count23 L i j k,Xij_symm L k j,Nat.mul_zero]
    congr 1 <;> omega
  rw [reduce3 H]
  simp only [oldFace H]
  rw [triple_sum fr _ a b]
  rfl

theorem account (H : Raised L A) (fr : Zinc.Five s i j k l) :
    80 ≤ direct (pairs5 L i j k l s)+bonus3 (pairs5 L i j k l s) (triples5 L i j k l s) := by
  obtain ⟨o,h⟩ := H.hub
  have v := core h
  rw [pairCash H fr,show Skylark.trim A 0 (Finch.pay A 0)=cut A from rfl,faceCash H fr] at v
  omega

end Ternary.Bittern
