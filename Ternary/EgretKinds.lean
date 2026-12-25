import Ternary.EgretPost

/-! The four blank axes consist of rays and isolated reciprocal pairs. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
structure Mates (A : List (Box 6)) (i j : Fin 6) : Prop where
  left : Xi A i=0
  right : Xi A j=0
  ij : i≠j
  four : Xij A i j=4
  away : ∀ k, k≠j → Xij A i k=0
  back : ∀ k, k≠i → Xij A j k=0

theorem Mates.flip (m : Mates A i j) : Mates A j i :=
  ⟨m.right,m.left,m.ij.symm,(Xij_symm _ _ _).trans m.four,m.back,m.away⟩

structure Ray (A : List (Box 6)) (i r : Fin 6) : Prop where
  off : Xi A i=0
  two : Xij A i r=2
  away : ∀ k, k≠r → Xij A i k=0

theorem clean (F : Fork A r s) (x : Xi A i=0) (p : tax A i j=2)
    (k) (d : k≠j) : Xij A i k=0 := by
  classical
  have a := sum_two_le (tax A i) d
  rw [p,F.tight,quiet,ite_eq_left x] at a
  have v : tax A i k=0 := by omega
  have e := F.exact_edge i k
  by_cases b : Xi A k=0
  · by_cases c : shout A k i
    · have g := shout_cost c x
      rw [Xij_symm] at g
      have : tax A k i=2 := by simp [tax,b,x,c]
      omega
    have : tax A k i=0 := by simp [tax,b,x,c]
    omega
  have : tax A k i=0 := by simp [tax,b]
  omega

theorem choose (F : Fork A r s) (x : Xi A i=0) :
    Ray A i r ∨ ∃ j, Mates A i j := by
  classical
  obtain ⟨y,t⟩ := F.classes x
  rcases t with q|⟨q,_⟩
  · obtain ⟨j,ne⟩ : ∃ j, tax A i j≠0 := by
      apply Classical.byContradiction
      intro n
      have e (j) : tax A i j=0 := by
        apply Classical.byContradiction; exact fun v => n ⟨j,v⟩
      have a := F.tight i
      rw [funext e,sumI_zero,quiet,ite_eq_left x] at a; omega
    have jr : j≠r := by intro e; subst j; simp [tax,x,q,F.two] at ne
    have js : j≠s := by intro e; subst j; simp [tax,x,y,F.three] at ne
    have b := F.blank j jr js
    have a : shout A i j := by
      by_cases e : shout A i j
      · exact e
      simp [tax,x,b,e] at ne
    have v : tax A i j=2 := by simp [tax,x,b,a]
    have w : tax A j i=2 := by
      have g := shout_cost a b
      rw [F.exact_edge,v] at g
      by_cases t : shout A j i
      · simp [tax,b,x,t]
      · simp [tax,b,x,t] at g
    exact .inr ⟨j,x,b,(call_edge a).1,by rw [F.exact_edge,v,w],
      clean F x v,clean F b w⟩
  · have t : tax A i r=2 := by simp [tax,x,F.two,q]
    exact .inl ⟨x,q,clean F x t⟩

end Ternary.Egret
