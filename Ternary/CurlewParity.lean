import Ternary.CurlewLock

/-! The old blank pairs occur in multiples of four. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Lock.congruence (F : Lock A s) :
    spoke A s≤2 ∨ 6≤spoke A s := by
  let M (i j) := if i<j ∧ i≠s ∧ j≠s then Xij A i j/4 else 0
  let G (i j) := Xij A s i*(if j=s then 1 else 0)
  have e (i j) : Xij A i j=4*M i j+4*M j i+G i j+G j i := by
    by_cases y : i=j
    · subst j; by_cases u : i=s
      · simp [u,M,G,diag]
      simp [u,M,G,diag]
    by_cases a : i=s
    · subst i; simp [M,G,Ne.symm y]
    by_cases b : j=s
    · subst j; simp [M,G,y,Xij_symm A i s]
    have t := F.four a b
    simp only [M,G,Xij_symm A j i,a,b,ne_eq,not_false_eq_true,
      ite_false,Nat.mul_zero,and_true]
    split <;> split <;> omega
  have h : sumI (spoke A)=
      4*sumI (fun i => sumI (M i))+4*sumI (fun j => sumI (fun i => M i j))+
      sumI (fun i => sumI (G i))+sumI (fun j => sumI (fun i => G i j)) := by
    have p : Xij A = fun i j => 4*M i j+4*M j i+G i j+G j i := funext (fun i => funext (e i))
    unfold spoke; rw [p]; simp only [sumI_add,sumI_mul]
  have u : sumI (fun i => sumI (G i))=spoke A s := by
    simp only [G,sumI_mul,sumI_delta,Nat.mul_one]; rfl
  rw [sp_sum,F.base.c,← transpose M,← transpose G,u] at h
  omega

end Ternary.Curlew
