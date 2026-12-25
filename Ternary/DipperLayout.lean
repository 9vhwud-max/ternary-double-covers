import Ternary.DipperArms

/-! Keep an ordered label on the matching when changing the cut axis. -/
namespace Ternary.Dipper
open Lower Chart
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding gap
open Myrtle hiding premium
open Hazel Ibis Harrier Petrel

variable {A : List (Box 6)} {B : List (Box 5)} {s r i j k l : Fin 6} {o : Fin 6 → Z}
variable {v w : Z}

theorem Arms.off (H : Arms A s r o) (ir : i≠r) (is' : i≠s) :
    Xij A i r=0 ∧ Xij A i s=0 := by
  obtain ⟨_,_,jr,js,_,u⟩ := H.pair i ir is'
  exact ⟨u _ jr.symm,u _ js.symm⟩

theorem Arms.unique (H : Arms A s r o) (pos : 0<Xij A i j) (ne : k≠j) :
    Xij A i k=0 := by
  by_cases e : i=r
  · subst i
    have q : j=s := by
      by_cases jr : j=r
      · simp [Xij,jr] at pos
      by_cases js : j=s
      · exact js
      rw [Xij_symm,(H.off jr js).1] at pos; omega
    subst j
    by_cases kr : k=r
    · simp [kr,Xij]
    rw [Xij_symm]; exact (H.off kr ne).1
  by_cases f : i=s
  · subst i
    have q : j=r := by
      by_cases js : j=s
      · simp [Xij,js] at pos
      by_cases jr : j=r
      · exact jr
      rw [Xij_symm,(H.off jr js).2] at pos; omega
    subst j
    by_cases ks : k=s
    · simp [ks,Xij]
    rw [Xij_symm]; exact (H.off ne ks).2
  obtain ⟨w,_,_,_,_,u⟩ := H.pair i e f
  have : j=w := by
    by_cases g : j=w
    · exact g
    rw [u _ g] at pos; omega
  subst j; exact u k ne

theorem outside (r s j k : Fin 6) : ∃ i, i≠r ∧ i≠s ∧ i≠j ∧ i≠k := by
  apply Classical.byContradiction; intro p
  have z (i : Fin 6) : 1≤(if i=r then 1 else 0)+(if i=s then 1 else 0)+
      (if i=j then 1 else 0)+(if i=k then 1 else 0) := by
    by_cases a : i=r
    · rw [ite_eq_left a]; omega
    by_cases b : i=s
    · rw [ite_eq_left b]; omega
    by_cases c : i=j
    · rw [ite_eq_left c]; omega
    have d : i=k := Classical.byContradiction (fun d => p ⟨i,a,b,c,d⟩)
    rw [ite_eq_left d]; omega
  have t := sumI_mono z
  simp only [sumI_add,sumI_delta,sumOne] at t
  omega

structure Layout (A : List (Box 6)) (i j k l r s : Fin 6) : Prop where
  ij : i≠j
  ik : i≠k
  il : i≠l
  ir : i≠r
  is' : i≠s
  jk : j≠k
  jl : j≠l
  jr : j≠r
  js : j≠s
  kl : k≠l
  kr : k≠r
  ks : k≠s
  lr : l≠r
  ls : l≠s
  rs : r≠s
  cut : 0<Xij A i j
  left : 0<Xij A k l
  right : 0<Xij A r s

theorem Layout.rotate (D : Layout A i j k l r s) : Layout A r s i j k l :=
  ⟨D.rs,D.ir.symm,D.jr.symm,D.kr.symm,D.lr.symm,D.is'.symm,D.js.symm,D.ks.symm,D.ls.symm,
   D.ij,D.ik,D.il,D.jk,D.jl,D.kl,D.right,D.cut,D.left⟩

theorem Layout.flip (D : Layout A i j k l r s) : Layout A j i k l r s :=
  ⟨D.ij.symm,D.jk,D.jl,D.jr,D.js,D.ik,D.il,D.ir,D.is',D.kl,D.kr,D.ks,D.lr,D.ls,D.rs,
    by rw [Xij_symm]; exact D.cut,D.left,D.right⟩

theorem Arms.layout (H : Arms A s r o) (ir : i≠r) (is' : i≠s) :
    ∃ j k l, Layout A i j k l r s ∧ Xij A i j=4 ∧ Xij A k l=4 := by
  obtain ⟨j,ij,jr,js,x,u⟩ := H.pair i ir is'
  obtain ⟨k,kr,ks,ki,kj⟩ := outside r s i j
  obtain ⟨l,kl,lr,ls,y,_⟩ := H.pair k kr ks
  have v : 0<Xij A j i := by rw [Xij_symm,x]; decide
  have il : i≠l := by
    intro e; subst l
    rw [Xij_symm,u k kj] at y; omega
  have jl : j≠l := by
    intro e; subst l
    rw [Xij_symm,H.unique v ki] at y; omega
  have := H.stem
  exact ⟨j,k,l,⟨ij,ki.symm,il,ir,is',kj.symm,jl,jr,js,kl,kr,ks,lr,ls,H.rs,
    by omega,by omega,by omega⟩,x,y⟩

end Ternary.Dipper
