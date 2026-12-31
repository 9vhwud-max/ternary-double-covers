import Ternary.ChinwingStability

/-! Nonconstant profiles have at least one word per position. -/
namespace Ternary.Plumelet
open Cycle Lift
set_option maxHeartbeats 6740000
set_option maxRecDepth 6746

open Stonebird Goldwing

theorem positive {d i j k : Nat} (p : i+j+k=d) : 1 ≤ ways d i j k := by
  induction d generalizing i j k with
  | zero => exact Nat.le_refl 1
  | succ d ih =>
    rw [ways]
    by_cases a : 0<i
    · have u := ih (i:=i-1) (j:=j) (k:=k) (by omega)
      rw [ite_eq_left a]
      omega
    by_cases b : 0<j
    · have u := ih (i:=i) (j:=j-1) (k:=k) (by omega)
      rw [ite_eq_left b]
      omega
    have v : 0<k := by omega
    have u := ih (i:=i) (j:=j) (k:=k-1) (by omega)
    rw [ite_eq_left v]
    omega

theorem sorted {d i j k t : Nat} (p : i+j+k=d)
    (a : i+t≤d) (b : j+t≤d) (c : k+t≤d) :
    ∃ u v w, w≤v ∧ v≤u ∧ u+v+w=d ∧ u+t≤d ∧ ways d i j k=ways d u v w := by
  by_cases r : j≤i
  · by_cases s : k≤j
    · exact ⟨i,j,k,s,r,p,a,rfl⟩
    by_cases h : k≤i
    · exact ⟨i,k,j,by omega,h,by omega,a,swap_right _ _ _ _⟩
    exact ⟨k,i,j,r,by omega,by omega,c,
      (swap_right _ _ _ _).trans (swap_left _ _ _ _)⟩
  by_cases s : k≤i
  · exact ⟨j,i,k,s,by omega,by omega,b,swap_left _ _ _ _⟩
  by_cases h : k≤j
  · exact ⟨j,k,i,by omega,h,by omega,b,
      (swap_left _ _ _ _).trans (swap_right _ _ _ _)⟩
  exact ⟨k,j,i,by omega,by omega,by omega,c,
    (swap_left _ _ _ _).trans ((swap_right _ _ _ _).trans (swap_left _ _ _ _))⟩

theorem nonconstant {d i j k : Nat} (p : i+j+k=d)
    (a : i+1≤d) (b : j+1≤d) (c : k+1≤d) : d ≤ ways d i j k := by
  induction d generalizing i j k with
  | zero => omega
  | succ d ih =>
    obtain ⟨u,v,w,y,z,m,n,l⟩ := sorted p a b c
    rw [l,ways,ite_eq_left (by omega : 0<u),ite_eq_left (by omega : 0<v)]
    have k' := positive (i:=u) (j:=v-1) (k:=w) (d:=d) (by omega)
    have f : u-1+v+w=d := by omega
    by_cases q : 1<d
    · have t := ih f (by omega) (by omega) (by omega)
      omega
    have t := positive f
    omega

end Ternary.Plumelet
