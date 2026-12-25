import Ternary.FinchScreen

/-! The residual group swaps endpoints and exchanges the two pairs of blanks. -/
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

def chain : Ten := ⟨0,0,3,0,4,0,0,0,0,3⟩
def branch : Ten := ⟨0,0,3,0,4,0,0,3,0,0⟩
def spoke : Ten := ⟨0,0,4,0,4,0,0,0,0,2⟩
def splitSpokes : Ten := ⟨0,0,4,0,4,0,0,0,1,1⟩
def bridge : Ten := ⟨0,0,4,0,4,0,0,2,0,0⟩
def joined : Ten := ⟨0,0,4,0,4,0,1,0,1,0⟩

def identical (p q : Ten) :=
  decide (p.a=q.a ∧ p.b=q.b ∧ p.c=q.c ∧ p.d=q.d ∧ p.e=q.e ∧
    p.f=q.f ∧ p.g=q.g ∧ p.h=q.h ∧ p.i=q.i ∧ p.j=q.j)

theorem identical_iff (p q : Ten) : identical p q=true ↔ p=q := by
  cases p; cases q; simp [identical]

def listed (p : Ten) :=
  identical p chain || identical p branch || identical p spoke ||
    identical p splitSpokes || identical p bridge || identical p joined

theorem listed_iff (p : Ten) :
    listed p=true ↔ (p=chain ∨ p=branch ∨ p=spoke ∨ p=splitSpokes ∨ p=bridge ∨ p=joined) := by
  simp only [listed,Bool.or_eq_true,identical_iff,or_assoc]

def reverseIL (p : Ten) : Ten :=
  ⟨p.f,p.h,p.c,p.j,p.e,p.a,p.g,p.b,p.i,p.d⟩

theorem reverseIL_eq (L : List (Box 5)) (i j k l s : Fin 5) :
    reverseIL (pairs5 L i j k l s) = pairs5 L l j k i s := by
  simp only [reverseIL,pairs5,edgeList,Xij_symm L l j,Xij_symm L l k,Xij_symm L l i,Xij_symm L j i,Xij_symm L k i]

theorem reverseIL_fr (f : Zinc.Five s i j k l) : Zinc.Five s l j k i := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := f
  refine ⟨sl,sj,sk,si,jl.symm,kl.symm,il.symm,jk,ij.symm,ik.symm,?_⟩
  intro t; rcases all t with e|e|e|e|e <;> simp [e]

def reverseJK (p : Ten) : Ten :=
  ⟨p.b,p.a,p.c,p.d,p.e,p.h,p.i,p.f,p.g,p.j⟩

theorem reverseJK_eq (L : List (Box 5)) (i j k l s : Fin 5) :
    reverseJK (pairs5 L i j k l s) = pairs5 L i k j l s := by
  simp only [reverseJK,pairs5,edgeList,Xij_symm L k j]

theorem reverseJK_fr (f : Zinc.Five s i j k l) : Zinc.Five s i k j l := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := f
  refine ⟨si,sk,sj,sl,ik,ij,il,jk.symm,kl,jl,?_⟩
  intro t; rcases all t with e|e|e|e|e <;> simp [e]

def exchange (p : Ten) : Ten :=
  ⟨p.a,p.f,p.e,p.g,p.c,p.b,p.d,p.h,p.j,p.i⟩

theorem exchange_eq (L : List (Box 5)) (i j k l s : Fin 5) :
    exchange (pairs5 L i j k l s) = pairs5 L j i l k s := by
  simp only [exchange,pairs5,edgeList,Xij_symm L j i,Xij_symm L l k]

theorem exchange_fr (f : Zinc.Five s i j k l) : Zinc.Five s j i l k := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := f
  refine ⟨sj,si,sl,sk,ij.symm,jl,jk,il,ik,kl.symm,?_⟩
  intro t; rcases all t with e|e|e|e|e <;> simp [e]

def turn1 (p : Ten) := listed p || listed (reverseJK p)
def turn2 (p : Ten) := turn1 p || turn1 (reverseIL p)
def orbit (p : Ten) := turn2 p || turn2 (exchange p)

def Normal (L : List (Box 5)) (s : Fin 5) :=
  ∃ i j k l, Zinc.Five s i j k l ∧ listed (pairs5 L i j k l s)=true

theorem front_use (fr : Zinc.Five s i j k l)
    (h : turn1 (pairs5 L i j k l s)=true) : Normal L s := by
  rw [turn1,Bool.or_eq_true,reverseJK_eq] at h
  rcases h with u|u
  · exact ⟨_,_,_,_,fr,u⟩
  · exact ⟨_,_,_,_,reverseJK_fr fr,u⟩

theorem block_use (fr : Zinc.Five s i j k l)
    (h : turn2 (pairs5 L i j k l s)=true) : Normal L s := by
  rw [turn2,Bool.or_eq_true,reverseIL_eq] at h
  rcases h with u|u
  · exact front_use fr u
  · exact front_use (reverseIL_fr fr) u

theorem normal_use (fr : Zinc.Five s i j k l)
    (h : orbit (pairs5 L i j k l s)=true) : Normal L s := by
  rw [orbit,Bool.or_eq_true,exchange_eq] at h
  rcases h with u|u
  · exact block_use fr u
  · exact block_use (exchange_fr fr) u

end Ternary.Finch
