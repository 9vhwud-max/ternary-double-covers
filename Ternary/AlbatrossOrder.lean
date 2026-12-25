import Ternary.AlbatrossVotes

/-! Orient the four blanks by a maximal integer label. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
def score (p : Ten) :=
  35184372088832*p.a+1099511627776*p.b+34359738368*p.c+1073741824*p.e+
    33554432*p.f+1048576*p.h+32768*p.d+1024*p.g+32*p.i+1*p.j

def sorted (p : Ten) := decide (
  score ⟨p.b,p.e,p.h,p.i,p.a,p.c,p.d,p.f,p.g,p.j⟩ ≤ score p ∧
  score ⟨p.c,p.f,p.h,p.j,p.a,p.b,p.d,p.e,p.g,p.i⟩ ≤ score p ∧
  score ⟨p.e,p.a,p.f,p.g,p.b,p.h,p.i,p.c,p.d,p.j⟩ ≤ score p ∧
  score ⟨p.f,p.a,p.e,p.g,p.c,p.h,p.j,p.b,p.d,p.i⟩ ≤ score p ∧
  score ⟨p.h,p.b,p.e,p.i,p.c,p.f,p.j,p.a,p.d,p.g⟩ ≤ score p ∧
  score ⟨p.a,p.c,p.b,p.d,p.f,p.e,p.g,p.h,p.j,p.i⟩ ≤ score p ∧
  score ⟨p.a,p.e,p.f,p.g,p.b,p.c,p.d,p.h,p.i,p.j⟩ ≤ score p ∧
  score ⟨p.a,p.f,p.e,p.g,p.c,p.b,p.d,p.h,p.j,p.i⟩ ≤ score p ∧
  score ⟨p.b,p.a,p.c,p.d,p.e,p.h,p.i,p.f,p.g,p.j⟩ ≤ score p ∧
  score ⟨p.h,p.f,p.c,p.j,p.e,p.b,p.i,p.a,p.g,p.d⟩ ≤ score p)

theorem best {M : Nat} (P : Nat → Prop)
    (ne : ∃ z, P z) (bd : ∀ z, P z → z≤M) :
    ∃ x, P x ∧ ∀ y, P y → y≤x := by
  induction M with
  | zero =>
    obtain ⟨x,h⟩ := ne
    exact ⟨x,h,fun y a => Nat.le_trans (bd y a) (Nat.zero_le x)⟩
  | succ m ih =>
    by_cases h : P (m+1)
    · exact ⟨m+1,h,bd⟩
    · apply ih
      intro y a
      have := bd y a
      have : y≠m+1 := fun e => h (e ▸ a)
      omega

set_option maxHeartbeats 3900000 in
theorem relabel (fr : Five s i j k l)
    (h : ∀ {a b c d}, Five s a b c d →
        score (pairs5 L a b c d s) ≤ score (pairs5 L i j k l s)) :
    sorted (pairs5 L i j k l s)=true := by
  obtain ⟨si,sj,sk,sl,ij,ik,il,jk,jl,kl,all⟩ := fr
  have f0 : Five s k i j l := by
    refine ⟨sk,si,sj,sl,ik.symm,jk.symm,kl,ij,il,jl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r0 := h f0
  have f1 : Five s l i j k := by
    refine ⟨sl,si,sj,sk,il.symm,jl.symm,kl.symm,ij,ik,jk,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r1 := h f1
  have f2 : Five s j k i l := by
    refine ⟨sj,sk,si,sl,jk,ij.symm,jl,ik.symm,kl,il,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r2 := h f2
  have f3 : Five s j l i k := by
    refine ⟨sj,sl,si,sk,jl,ij.symm,jk,il.symm,kl.symm,ik,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r3 := h f3
  have f4 : Five s k l i j := by
    refine ⟨sk,sl,si,sj,kl,ik.symm,jk.symm,il.symm,jl.symm,ij,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r4 := h f4
  have f5 : Five s i j l k := by
    refine ⟨si,sj,sl,sk,ij,il,ik,jl,jk,kl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r5 := h f5
  have f6 : Five s j i k l := by
    refine ⟨sj,si,sk,sl,ij.symm,jk,jl,ik,il,kl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r6 := h f6
  have f7 : Five s j i l k := by
    refine ⟨sj,si,sl,sk,ij.symm,jl,jk,il,ik,kl.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r7 := h f7
  have f8 : Five s i k j l := by
    refine ⟨si,sk,sj,sl,ik,ij,il,jk.symm,kl,jl,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r8 := h f8
  have f9 : Five s l k j i := by
    refine ⟨sl,sk,sj,si,kl.symm,jl.symm,il.symm,jk.symm,ik.symm,ij.symm,?_⟩
    intro a; rcases all a with e|e|e|e|e <;> simp [e]
  have r9 := h f9
  simp only [pairs5,edgeList,Xij_symm L j i,Xij_symm L k i,Xij_symm L l i,
    Xij_symm L k j,Xij_symm L l j,Xij_symm L l k] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  exact decide_eq_true ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9⟩

theorem sort (L : List (Box 5)) (s : Fin 5) :
    ∃ i j k l, Five s i j k l ∧ sorted (pairs5 L i j k l s)=true := by
  let P (x : Nat) := ∃ a b c d, Five s a b c d ∧ x=score (pairs5 L a b c d s)
  have ne : ∃ x, P x := by
    obtain ⟨i,j,u,v,w⟩ := (show ∀ z : Fin 5, ∃ i j, z≠i ∧ z≠j ∧ i≠j by decide) s
    obtain ⟨k,l,f⟩ := Zinc.complete u v w
    exact ⟨_,i,j,k,l,f,rfl⟩
  have bd : ∀ x, P x → x≤35184372088832*C L 2 := by
    rintro x ⟨a,b,c,d,h,rfl⟩
    have e := Finch.mass_pairs L h
    unfold Spruce.mass at e; unfold score
    omega
  obtain ⟨x,⟨i,j,k,l,fr,rfl⟩,u⟩ := best P ne bd
  exact ⟨i,j,k,l,fr,relabel fr (fun {a b c d} f => u _ ⟨a,b,c,d,f,rfl⟩)⟩

def leading (p : Ten) := decide (
  p.b≤p.a ∧ p.c≤p.b ∧ p.e≤p.b ∧ p.f≤p.b ∧ p.h≤p.a)

set_option maxHeartbeats 3500000 in
theorem lead {p : Ten} (h : Spruce.mass p≤16) (r : sorted p=true) :
    leading p=true := by
  unfold Spruce.mass at h
  unfold sorted at r
  have high : score p < 35184372088832*p.a+1099511627776*p.b+1099511627776 := by
    unfold score; omega
  have high' : score p < 35184372088832*p.a+35184372088832 := by
    unfold score; omega
  have low (x : Ten) : 35184372088832*x.a+1099511627776*x.b≤score x := by
    unfold score; omega
  have front {x : Ten} (t : score x≤score p) : x.a≤p.a := by
    have a := Nat.lt_of_le_of_lt (Nat.le_trans (low _) t) high'
    clear t high high' r h
    omega
  have later {x : Ten} (t : score x≤score p) (eq : x.a=p.a) : x.b≤p.b := by
    have a := Nat.lt_of_le_of_lt (Nat.le_trans (low _) t) high
    clear t high high' r h
    omega
  obtain ⟨a,_,_,_,b,c,d,e,_⟩ := of_decide_eq_true r
  exact decide_eq_true ⟨front a,later c rfl,later d rfl,later e rfl,front b⟩

end Ternary.Albatross
